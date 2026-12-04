module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Wilson
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Exact p-adic Valuation and Quotient-Polynomial Factorization for OEIS A392714

For each positive integer `n`, the alternating sum of compositions of `2n` weighted `n`-th order
differential operators `w_i * (d/dx)^n` on the real line collapses to an integer multiple `a(n)`
of `Wronskian(w_1, ..., w_{2n}) * (d/dx)^n` (Dzhumadil'daev, 2014; Kiselev, 2025; OEIS A392714,
Shah, 2026; Shah and Kiselev, 2026). Evaluating on the monomial basis `1, x, ..., x^{2n-1}` yields
the late-growing permutation formula
`a(n) * prod_{k < 2n} k! = sum_{sigma in Phi_n} sign(sigma) * prod_{k=1}^{2n-1} E_k! / (E_k - n)!`.
Shah and Kiselev proved `v_p(a(p)) >= p - 1` for every prime `p` and conjectured that
`v_p(a(p)) = p - 1` holds for every prime `p`.

We prove this conjecture for all primes `p`, together with the exact leading `p`-adic residue of
`a(p)`, the complete alternating differential-operator characterization and strict positivity
`a(n) > 0` for all `n >= 1`, and a multivariate quotient-polynomial factorization over `S_{2n-1}`:

1. **Smooth operator identity and late-growing formula**: Every smooth tuple `w_1, ..., w_{2n}, f`
   on `ℝ` satisfies the alternating differential-operator Wronskian identity with a unique integer
   constant characterized by the falling-factorial sum over late-growing permutations `Phi_n`.
2. **Positive-root factorization and strict positivity**: Via exponential weights and a finite
   polynomial determinant expansion, `a(n) * prod_{k < 2n} k! = (n!)^{2n-1} * D(n)` where `D(n)`
   is the `[u_1^n ... u_{2n-1}^n]` coefficient of `prod_{1 <= i <= j <= 2n-1} (u_i + ... + u_j)`,
   counting balanced interval choices; an explicit witness gives `D(n) >= 1` and `a(n) >= 1` for
   all `n >= 1`, together with `a(1) = 1`, `a(2) = 2`, `a(3) = 90` and a general valuation bound.
3. **Master quotient-polynomial factorization and fiber localization**: For every `n >= 1`,
   `sum_{x in S_{2n-1}} sign(x) * prod_{k=1}^{2n-2} t_k^{floor(S_k(x) / n)}
   = prod_{k=1}^{2n-2} (t_k^k - t_k^{k-1})`. Consequently, on `Phi_n` every quotient fiber
   `floor(E_k / n) = q_k` vanishes in signed count except `q = (1, ..., 1)`, which has signed sum
   `(-1)^{n-1}`; this recovers the parity identity of Shah and Kiselev and yields the universal
   signed floor-product identity `sum_{sigma in Phi_n} sign(sigma) prod_k floor(E_k / n)
   = (-1)^{n-1}` for all `n >= 1`.
4. **Exact `p`-adic valuation and leading digit**: For every prime `p`, `p <= E_k < p^2` on
   `Phi_p`, Wilson's theorem controls every falling factorial and superfactorial factor modulo `p`,
   `v_p(a(p)) = p - 1`, `(a(p) / p^{p-1}) * (prod_{r < p} r!)^2 = 1 (mod p)`, and
   `D(p) = 1 (mod p)`.
-/

@[expose] public section

namespace OeisA392714

/-! ## Public definitions -/

/-- Iterated composition `(u_0 D^n ∘ u_1 D^n ∘ ⋯ ∘ u_{m-1} D^n) f` of weighted `n`-th order
differential operators `u_k · (d/dx)^n` on the real line. -/
noncomputable def weightedDerivComp (n : ℕ) : List (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)
  | [], f => f
  | u :: us, f => fun x => u x * iteratedDeriv n (weightedDerivComp n us f) x

/-- Alternating sum `∑_{σ ∈ S_{2n}} sign(σ) (w_{σ(0)} D^n ∘ ⋯ ∘ w_{σ(2n-1)} D^n) f` of
compositions of `2n` weighted `n`-th order differential operators on the real line. -/
noncomputable def alternatingDiffOp (n : ℕ) (w : Fin (2 * n) → ℝ → ℝ) (f : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (2 * n)), (Equiv.Perm.sign σ : ℤ) *
    weightedDerivComp n (List.ofFn fun i : Fin (2 * n) => w (σ i)) f x

/-- Wronskian determinant `det (D^i w_j(x))_{0 ≤ i, j < 2n}` of `2n` functions on `ℝ`. -/
noncomputable def wronskian (n : ℕ) (w : Fin (2 * n) → ℝ → ℝ) (x : ℝ) : ℝ :=
  Matrix.det fun i j : Fin (2 * n) => iteratedDeriv i.1 (w j) x

/-- Defining predicate of OEIS A392714: `m` is a positive integer satisfying
`alternatingDiffOp n w f x = m * wronskian n w x * iteratedDeriv n f x` for all smooth
functions `w_0, ..., w_{2n-1}, f` on `ℝ`. -/
def IsWronskianConst (n m : ℕ) : Prop :=
  0 < m ∧
    ∀ (w : Fin (2 * n) → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ i : Fin (2 * n), ContDiff ℝ (⊤ : ℕ∞) (w i)) →
      ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x : ℝ, alternatingDiffOp n w f x = (m : ℝ) * wronskian n w x * iteratedDeriv n f x

/-- Barnes superfactorial `G(m) = ∏_{k=0}^{m-1} k!`, equal to the monomial Wronskian
`Wronskian(1, x, ..., x^{m-1})`. -/
def superfactorial (m : ℕ) : ℕ :=
  ∏ k ∈ Finset.range m, k.factorial

/-- Reversed tail degree sum `∑_{j=0}^{k-1} σ(2n - 1 - j)` of a permutation `σ ∈ S_{2n}`. -/
def revStepSum (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) (k : ℕ) : ℕ :=
  ∑ j : Fin (2 * n), if j.1 < k then (σ j.rev).1 else 0

/-- Intermediate monomial exponent `E_k(σ) = (∑_{j=0}^{k-1} σ(2n - 1 - j)) - (k - 1) n` before the
`k`-th differentiation from the right. -/
def lateExcess (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) (k : ℕ) : ℕ :=
  revStepSum n σ k - (k - 1) * n

/-- Set `Φ_n` of contributing late-growing permutations `σ ∈ S_{2n}` with `σ(0) = 0` and
`E_k(σ) ≥ n` for all `1 ≤ k ≤ 2n - 1`. -/
def lateGrowingPerms (n : ℕ) : Finset (Equiv.Perm (Fin (2 * n))) :=
  Finset.univ.filter fun σ =>
    (∀ i : Fin (2 * n), i.1 = 0 → (σ i).1 = 0) ∧
    ∀ k : Fin (2 * n - 1), n ≤ lateExcess n σ (k.1 + 1)

/-- Signed falling-factorial sum `∑_{σ ∈ Φ_n} sign(σ) ∏_{k=1}^{2n-1} E_k(σ)! / (E_k(σ) - n)!`,
equal to `a(n) * superfactorial (2n)`. -/
def lateGrowingRawSum (n : ℕ) : ℤ :=
  ∑ σ ∈ lateGrowingPerms n, (Equiv.Perm.sign σ : ℤ) *
    ∏ k ∈ Finset.Icc 1 (2 * n - 1), ((lateExcess n σ k).descFactorial n : ℤ)

/-- Explicit sequence `a(n)` (OEIS A392714), defined for `n ≥ 1` as
`lateGrowingRawSum n / superfactorial (2n)` and proved below to be the unique positive integer
satisfying `IsWronskianConst n (oeisA392714 n)`. -/
def oeisA392714 (n : ℕ) : ℕ :=
  (lateGrowingRawSum n).toNat / superfactorial (2 * n)

/-- Balanced interval-choice tables selecting `c(i, j) ∈ {i, ..., j - 1}` for every pair
`0 ≤ i < j < 2n` (normalized to `0` when `i ≥ j`) so that each label `k ∈ {0, ..., 2n - 2}` is
selected exactly `n` times. -/
def balancedIntervalChoices (n : ℕ) :
    Finset ((Fin (2 * n) × Fin (2 * n)) → Fin (2 * n - 1)) :=
  Finset.univ.filter fun c =>
    (∀ p : Fin (2 * n) × Fin (2 * n),
      (p.1.1 < p.2.1 → p.1.1 ≤ (c p).1 ∧ (c p).1 < p.2.1) ∧
      (¬ p.1.1 < p.2.1 → (c p).1 = 0)) ∧
    ∀ k : Fin (2 * n - 1),
      (Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        p.1.1 < p.2.1 ∧ c p = k).card = n

/-- Normalized positive integer constant `D(n) = |balancedIntervalChoices n|`, satisfying
`a(n) * superfactorial (2n) = (n!)^{2n-1} * D(n)`. -/
def reducedWronskianConst (n : ℕ) : ℕ :=
  (balancedIntervalChoices n).card

/-- Type-A positive-root product `∏_{0 ≤ i ≤ j < m} (X_i + X_{i+1} + ⋯ + X_j)` in
`ℤ[X_0, ..., X_{m-1}]`. -/
noncomputable def positiveRootProd (m : ℕ) : MvPolynomial (Fin m) ℤ :=
  ∏ i : Fin m, ∏ j : Fin m,
    if i.1 ≤ j.1 then
      ∑ k : Fin m, if i.1 ≤ k.1 ∧ k.1 ≤ j.1 then MvPolynomial.X k else 0
    else 1

/-- Prefix sum `S_k(τ) = ∑_{j=0}^{k-1} (τ(j) + 1)` of a permutation `τ` of `{1, ..., m}`. -/
def permPrefixSum (m : ℕ) (τ : Equiv.Perm (Fin m)) (k : ℕ) : ℕ :=
  ∑ j : Fin m, if j.1 < k then (τ j).1 + 1 else 0

/-- Multivariate signed prefix-sum quotient polynomial
`∑_{τ ∈ S_{2n-1}} sign(τ) ∏_{k=1}^{2n-2} X_k^{⌊S_k(τ) / n⌋}` in `ℤ[X_0, ..., X_{2n-3}]`. -/
noncomputable def quotientPoly (n : ℕ) : MvPolynomial (Fin (2 * n - 2)) ℤ :=
  ∑ τ : Equiv.Perm (Fin (2 * n - 1)),
    MvPolynomial.C (Equiv.Perm.sign τ : ℤ) *
      ∏ k : Fin (2 * n - 2),
        MvPolynomial.X k ^ (permPrefixSum (2 * n - 1) τ (k.1 + 1) / n)

/-! ## Section 1: Alternating differential operators and late-growing permutations -/

private theorem smooth_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  contDiff_infty.mpr fun k => (contDiff_infty.mp hg (k + 1)).deriv'

private theorem smooth_iteratedDeriv {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k g) := by
  induction k generalizing g with
  | zero => simpa using hg
  | succ k ih => simpa [iteratedDeriv_succ'] using ih (smooth_deriv hg)

private theorem iteratedDeriv_add_smooth {u v : ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => u y + v y) x = iteratedDeriv n u x + iteratedDeriv n v x :=
  iteratedDeriv_add (contDiff_infty.mp hu n).contDiffAt (contDiff_infty.mp hv n).contDiffAt

private theorem iteratedDeriv_sum_smooth {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (g i)) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => ∑ i ∈ s, g i y) x =
      ∑ i ∈ s, iteratedDeriv n (g i) x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have ha : ContDiff ℝ (⊤ : ℕ∞) (g a) := hg a (Finset.mem_cons_self a s)
    have hs : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (g i) :=
      fun i hi => hg i (Finset.mem_cons_of_mem hi)
    have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ i ∈ s, g i y) :=
      ContDiff.sum fun i hi => hs i hi
    simp only [Finset.sum_cons]
    rw [iteratedDeriv_add_smooth ha hsum, ih hs]

private theorem iteratedDeriv_leibniz {u v : ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (n : ℕ) :
    ∀ x : ℝ, iteratedDeriv n (fun y => u y * v y) x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv k u x * iteratedDeriv (n - k) v x := by
  induction n generalizing u v with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    have hdu : ContDiff ℝ (⊤ : ℕ∞) (deriv u) := smooth_deriv hu
    have hdv : ContDiff ℝ (⊤ : ℕ∞) (deriv v) := smooth_deriv hv
    have hdiffu : Differentiable ℝ u := (contDiff_infty.mp hu 1).differentiable one_ne_zero
    have hdiffv : Differentiable ℝ v := (contDiff_infty.mp hv 1).differentiable one_ne_zero
    have hmul : deriv (fun y => u y * v y) = fun y => deriv u y * v y + u y * deriv v y := by
      ext y
      exact deriv_mul (hdiffu y) (hdiffv y)
    rw [iteratedDeriv_succ', hmul,
      iteratedDeriv_add_smooth (hdu.mul hv) (hu.mul hdv),
      ih hdu hv x, ih hu hdv x]
    have hA : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv k (deriv u) x * iteratedDeriv (n - k) v x =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * iteratedDeriv (k + 1) u x * iteratedDeriv (n - k) v x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← iteratedDeriv_succ']
    have hB : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv k u x * iteratedDeriv (n - k) (deriv v) x =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * iteratedDeriv k u x * iteratedDeriv (n + 1 - k) v x := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← iteratedDeriv_succ']
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n - k + 1 = n + 1 - k := by omega
      rw [hsub]
    rw [hA, hB, Finset.sum_range_succ, Finset.sum_range_succ' (fun k =>
      (n.choose k : ℝ) * iteratedDeriv k u x * iteratedDeriv (n + 1 - k) v x)]
    rw [Finset.sum_range_succ' (fun k =>
      ((n + 1).choose k : ℝ) * iteratedDeriv k u x * iteratedDeriv (n + 1 - k) v x),
      Finset.sum_range_succ (fun k =>
      ((n + 1).choose (k + 1) : ℝ) * iteratedDeriv (k + 1) u x *
        iteratedDeriv (n + 1 - (k + 1)) v x)]
    have hmid : ∑ k ∈ Finset.range n,
        (n.choose k : ℝ) * iteratedDeriv (k + 1) u x * iteratedDeriv (n - k) v x +
        ∑ k ∈ Finset.range n,
          (n.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) u x *
            iteratedDeriv (n + 1 - (k + 1)) v x =
        ∑ k ∈ Finset.range n,
          ((n + 1).choose (k + 1) : ℝ) * iteratedDeriv (k + 1) u x *
            iteratedDeriv (n + 1 - (k + 1)) v x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ]
      push_cast
      ring
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub, Nat.cast_one, one_mul] at hmid ⊢
    linarith [hmid]

private theorem iteratedDeriv_prod_expansion (n r : ℕ) :
    ∃ (β : Type) (_ : Fintype β) (c : β → ℤ) (e : β → Fin r → ℕ),
      (∀ b : β, ∑ j : Fin r, e b j = n) ∧
      ∀ (h : Fin r → ℝ → ℝ), (∀ j, ContDiff ℝ (⊤ : ℕ∞) (h j)) →
        ∀ x : ℝ, iteratedDeriv n (fun y => ∏ j : Fin r, h j y) x =
          ∑ b : β, (c b : ℝ) * ∏ j : Fin r, iteratedDeriv (e b j) (h j) x := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero =>
      refine ⟨Unit, inferInstance, fun _ => 1, fun _ => Fin.elim0, fun _ => rfl, ?_⟩
      intro h _ x
      simp
    | succ n =>
      refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun b => b.elim, ?_⟩
      intro h _ x
      simp [iteratedDeriv_const]
  | succ r ih =>
    choose β hfin c e hsum heq using fun k : Fin (n + 1) => ih (n - k.1)
    let _ : ∀ k : Fin (n + 1), Fintype (β k) := hfin
    refine ⟨Σ k : Fin (n + 1), β k, inferInstance,
      fun p => (n.choose p.1.1 : ℤ) * c p.1 p.2,
      fun p => Fin.cons p.1.1 (e p.1 p.2), ?_, ?_⟩
    · intro p
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hsum p.1 p.2]
      have hle : p.1.1 ≤ n := Nat.lt_succ_iff.mp p.1.2
      omega
    · intro h hh x
      have htail : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∏ j : Fin r, h j.succ y) :=
        contDiff_prod fun j _ => hh j.succ
      have hprod : (fun y => ∏ j : Fin (r + 1), h j y) =
          fun y => h 0 y * ∏ j : Fin r, h j.succ y := by
        ext y; exact Fin.prod_univ_succ fun j => h j y
      rw [hprod, iteratedDeriv_leibniz (hh 0) htail n x, ← Fin.sum_univ_eq_sum_range,
        Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [heq k (fun j => h j.succ) (fun j => hh j.succ) x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Int.cast_mul, Int.cast_natCast]
      ring

private theorem weightedDerivComp_expansion (n m : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (coeff : α → ℤ) (ord : α → Fin m → ℕ) (ford : α → ℕ),
      (∀ a : α, (∑ i : Fin m, ord a i) + ford a = m * n) ∧
      (0 < m → ∀ a : α, n ≤ ford a) ∧
      ∀ (g : Fin m → ℝ → ℝ) (f : ℝ → ℝ),
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i)) → ContDiff ℝ (⊤ : ℕ∞) f →
        ∀ x : ℝ, weightedDerivComp n (List.ofFn g) f x =
          ∑ a : α, (coeff a : ℝ) *
            (∏ i : Fin m, iteratedDeriv (ord a i) (g i) x) *
            iteratedDeriv (ford a) f x := by
  induction m with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => Fin.elim0, fun _ => 0,
      fun _ => by simp, fun h => (Nat.not_lt_zero 0 h).elim, ?_⟩
    intro g f _ _ x
    simp [weightedDerivComp]
  | succ m ih =>
    rcases ih with ⟨α, hfinα, coeff, ord, ford, htot, hlb, heq⟩
    let _ : Fintype α := hfinα
    rcases iteratedDeriv_prod_expansion n (m + 1) with ⟨β, hfinβ, c, e, hsum, hpeq⟩
    let _ : Fintype β := hfinβ
    refine ⟨α × β, inferInstance,
      fun p => coeff p.1 * c p.2,
      fun p => Fin.cons 0 (fun i : Fin m => e p.2 i.castSucc + ord p.1 i),
      fun p => e p.2 (Fin.last m) + ford p.1, ?_, ?_, ?_⟩
    · intro p
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, zero_add]
      rw [Finset.sum_add_distrib]
      have he : (∑ i : Fin m, e p.2 i.castSucc) + e p.2 (Fin.last m) = n := by
        rw [← Fin.sum_univ_castSucc]; exact hsum p.2
      have ho : (∑ i : Fin m, ord p.1 i) + ford p.1 = m * n := htot p.1
      rw [Nat.succ_mul]
      omega
    · intro _ p
      dsimp only
      cases m with
      | zero =>
        have he : e p.2 (Fin.last 0) = n := by
          simpa using hsum p.2
        omega
      | succ m' =>
        have hf : n ≤ ford p.1 := hlb (Nat.succ_pos m') p.1
        omega
    · intro g f hg hf x
      rw [List.ofFn_succ, weightedDerivComp]
      have hfun : weightedDerivComp n (List.ofFn fun i : Fin m => g i.succ) f =
          fun y => ∑ a : α, (coeff a : ℝ) *
            (∏ i : Fin m, iteratedDeriv (ord a i) (g i.succ) y) *
            iteratedDeriv (ford a) f y := by
        ext y; exact heq (fun i => g i.succ) f (fun i => hg i.succ) hf y
      rw [hfun]
      have hterm_smooth : ∀ a ∈ (Finset.univ : Finset α),
          ContDiff ℝ (⊤ : ℕ∞) (fun y => (coeff a : ℝ) *
            (∏ i : Fin m, iteratedDeriv (ord a i) (g i.succ) y) *
            iteratedDeriv (ford a) f y) := by
        intro a _
        refine ((contDiff_const.mul ?_).mul (smooth_iteratedDeriv hf (ford a)))
        exact contDiff_prod fun i _ => smooth_iteratedDeriv (hg i.succ) (ord a i)
      have hsum_eq := iteratedDeriv_sum_smooth (Finset.univ : Finset α)
        (fun a y => (coeff a : ℝ) *
          (∏ i : Fin m, iteratedDeriv (ord a i) (g i.succ) y) *
          iteratedDeriv (ford a) f y) hterm_smooth n x
      dsimp only
      rw [hsum_eq, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      let hfac : Fin (m + 1) → ℝ → ℝ :=
        Fin.snoc (fun i : Fin m => iteratedDeriv (ord a i) (g i.succ))
          (iteratedDeriv (ford a) f)
      have hhfac : ∀ j : Fin (m + 1), ContDiff ℝ (⊤ : ℕ∞) (hfac j) := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa [hfac] using smooth_iteratedDeriv hf (ford a)
        · simpa [hfac] using smooth_iteratedDeriv (hg i.succ) (ord a i)
      have hrewrite : (fun y => (coeff a : ℝ) *
          (∏ i : Fin m, iteratedDeriv (ord a i) (g i.succ) y) *
          iteratedDeriv (ford a) f y) =
          fun y => (coeff a : ℝ) * ∏ j : Fin (m + 1), hfac j y := by
        ext y
        rw [Fin.prod_univ_castSucc]
        simp only [hfac, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      rw [hrewrite, iteratedDeriv_const_mul_field, hpeq hfac hhfac x,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcomp : ∀ (k l : ℕ) (u : ℝ → ℝ),
          iteratedDeriv k (iteratedDeriv l u) = iteratedDeriv (k + l) u := fun k l u => by
        ext y; simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
      rw [Fin.prod_univ_castSucc]
      simp only [hfac, Fin.snoc_castSucc, Fin.snoc_last, hcomp]
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, iteratedDeriv_zero, Int.cast_mul]
      ring

private theorem sum_range_eq (M : ℕ) :
    2 * (∑ k ∈ Finset.range M, k) = M * (M - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases M with
    | zero => simp
    | succ M' =>
      simp only [Nat.add_sub_cancel]
      ring

private theorem inj_sum_ge_and_eq_iff {M : ℕ} {d : Fin M → ℕ} (hd : Function.Injective d) :
    (∑ k ∈ Finset.range M, k ≤ ∑ i : Fin M, d i) ∧
      (∑ i : Fin M, d i = ∑ k ∈ Finset.range M, k → ∀ i : Fin M, d i < M) := by
  set s : Finset ℕ := Finset.univ.image d
  have hcard : s.card = M := by
    rw [Finset.card_image_of_injective _ hd, Finset.card_fin]
  have hsum_eq : ∑ i : Fin M, d i = ∑ x ∈ s, x :=
    (Finset.sum_image (f := id) fun _ _ _ _ h => hd h).symm
  let r : Finset ℕ := Finset.range M
  have hcr : (r \ s).card = (s \ r).card := by
    have h1 : (r \ s).card + (r ∩ s).card = r.card := Finset.card_sdiff_add_card_inter r s
    have h2 : (s \ r).card + (s ∩ r).card = s.card := Finset.card_sdiff_add_card_inter s r
    rw [Finset.inter_comm] at h2
    rw [Finset.card_range, ← hcard] at h1
    omega
  have hsr_ge : (s \ r).card * M ≤ ∑ x ∈ s \ r, x := by
    simpa using Finset.card_nsmul_le_sum (s \ r) _ M
      (fun x hx => Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hx).2))
  have hrs_le : ∑ x ∈ r \ s, x ≤ (r \ s).card * M := by
    simpa using Finset.sum_le_card_nsmul (r \ s) _ M
      (fun x hx => Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1))
  have hr_split : ∑ x ∈ r, x = (∑ x ∈ r \ s, x) + ∑ x ∈ r ∩ s, x := by
    conv_lhs => rw [← Finset.sdiff_union_inter r s,
      Finset.sum_union (Finset.disjoint_sdiff_inter r s)]
  have hs_split : ∑ x ∈ s, x = (∑ x ∈ s \ r, x) + ∑ x ∈ r ∩ s, x := by
    conv_lhs => rw [← Finset.sdiff_union_inter s r,
      Finset.sum_union (Finset.disjoint_sdiff_inter s r), Finset.inter_comm]
  constructor
  · rw [hsum_eq]
    change ∑ x ∈ r, x ≤ ∑ x ∈ s, x
    rw [hr_split, hs_split]
    rw [hcr] at hrs_le
    omega
  · intro heq i
    by_contra hni
    have hmem : d i ∈ s \ r :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem d (Finset.mem_univ i),
        fun h => hni (Finset.mem_range.mp h)⟩
    have hpos : 0 < (r \ s).card := by
      rw [hcr]; exact Finset.card_pos.mpr ⟨d i, hmem⟩
    rcases Finset.card_pos.mp hpos with ⟨y, hy⟩
    have hylt : y < M := Finset.mem_range.mp (Finset.mem_sdiff.mp hy).1
    have hrs_strict : ∑ x ∈ r \ s, x < (r \ s).card * M := by
      have herase : ∑ x ∈ (r \ s).erase y, x ≤ ((r \ s).erase y).card * M := by
        simpa using Finset.sum_le_card_nsmul ((r \ s).erase y) _ M
          (fun x hx => Nat.le_of_lt
            (Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1))
      have hsum_er : ∑ x ∈ r \ s, x = y + ∑ x ∈ (r \ s).erase y, x :=
        (Finset.add_sum_erase (r \ s) id hy).symm
      have hcard_er : ((r \ s).erase y).card + 1 = (r \ s).card :=
        Finset.card_erase_add_one hy
      rw [hsum_er, ← hcard_er, Nat.add_mul, one_mul]
      omega
    rw [hsum_eq] at heq
    change ∑ x ∈ s, x = ∑ x ∈ r, x at heq
    rw [hr_split, hs_split] at heq
    rw [hcr] at hrs_strict
    omega

private theorem exists_int_wronskian_identity {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℤ, ∀ (w : Fin (2 * n) → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ i : Fin (2 * n), ContDiff ℝ (⊤ : ℕ∞) (w i)) →
      ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x : ℝ, alternatingDiffOp n w f x = (a : ℝ) * wronskian n w x * iteratedDeriv n f x := by
  rcases weightedDerivComp_expansion n (2 * n) with
    ⟨α, hfinα, coeff, ord, ford, htot, hlb, heq⟩
  let _ : Fintype α := hfinα
  have h2n : 0 < 2 * n := by omega
  have hrange : ∑ k ∈ Finset.range (2 * n), k = n * (2 * n - 1) := by
    have h2 := sum_range_eq (2 * n)
    have hmul : 2 * (n * (2 * n - 1)) = 2 * n * (2 * n - 1) := by ring
    omega
  have hbudget : ∀ a : α, Function.Injective (ord a) →
      ford a = n ∧ ∀ i : Fin (2 * n), ord a i < 2 * n := by
    intro a hinj
    rcases inj_sum_ge_and_eq_iff hinj with ⟨hge, hlt⟩
    have hfge : n ≤ ford a := hlb h2n a
    have ht : (∑ i : Fin (2 * n), ord a i) + ford a = 2 * n * n := htot a
    rw [hrange] at hge hlt
    have hmul : n * (2 * n - 1) + n = 2 * n * n := by
      cases n with
      | zero => omega
      | succ n' =>
        have hsub : 2 * (n' + 1) - 1 = 2 * n' + 1 := by omega
        rw [hsub]; ring
    have hfn : ford a = n := by omega
    have hse : ∑ i : Fin (2 * n), ord a i = n * (2 * n - 1) := by omega
    exact ⟨hfn, hlt hse⟩
  let permOf : ∀ (a : α), Function.Injective (ord a) → Equiv.Perm (Fin (2 * n)) :=
    fun a hinj =>
      let g : Fin (2 * n) → Fin (2 * n) := fun i => ⟨ord a i, (hbudget a hinj).2 i⟩
      have hginj : Function.Injective g := fun i j hij => hinj (congrArg Fin.val hij)
      Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hginj)
  let termSign : α → ℤ := fun a =>
    if h : Function.Injective (ord a) then coeff a * (Equiv.Perm.sign (permOf a h) : ℤ) else 0
  refine ⟨∑ a : α, termSign a, ?_⟩
  intro w f hw hf x
  simp only [alternatingDiffOp]
  have hexp : ∀ σ : Equiv.Perm (Fin (2 * n)),
      (Equiv.Perm.sign σ : ℤ) *
        weightedDerivComp n (List.ofFn fun i : Fin (2 * n) => w (σ i)) f x =
      ∑ a : α, (coeff a : ℝ) *
        ((Equiv.Perm.sign σ : ℤ) *
          ∏ i : Fin (2 * n), iteratedDeriv (ord a i) (w (σ i)) x) *
        iteratedDeriv (ford a) f x := by
    intro σ
    rw [heq (fun i => w (σ i)) f (fun i => hw (σ i)) hf x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfactor : ∑ σ : Equiv.Perm (Fin (2 * n)),
      (coeff a : ℝ) *
        ((Equiv.Perm.sign σ : ℤ) *
          ∏ i : Fin (2 * n), iteratedDeriv (ord a i) (w (σ i)) x) *
        iteratedDeriv (ford a) f x =
      (coeff a : ℝ) *
        Matrix.det (fun i j : Fin (2 * n) => iteratedDeriv (ord a i) (w j) x) *
        iteratedDeriv (ford a) f x := by
    have hdet : Matrix.det (fun i j : Fin (2 * n) => iteratedDeriv (ord a i) (w j) x) =
        ∑ σ : Equiv.Perm (Fin (2 * n)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin (2 * n), iteratedDeriv (ord a i) (w (σ i)) x := by
      let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
        fun i j => iteratedDeriv (ord a i) (w j) x
      change A.det = _
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [hs, A, Matrix.transpose]
    rw [hdet, Finset.mul_sum, Finset.sum_mul]
  rw [hfactor]
  by_cases hinj : Function.Injective (ord a)
  · simp only [termSign, dif_pos hinj, Int.cast_mul]
    rw [(hbudget a hinj).1]
    have hperm : Matrix.det (fun i j : Fin (2 * n) => iteratedDeriv (ord a i) (w j) x) =
        ((Equiv.Perm.sign (permOf a hinj) : ℤ) : ℝ) * wronskian n w x := by
      let π := permOf a hinj
      let B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
        fun i j => iteratedDeriv i.1 (w j) x
      have hp := Matrix.det_permute π B
      change (B.submatrix π id).det = ((Equiv.Perm.sign π : ℤ) : ℝ) * B.det
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simpa [hs] using hp
    rw [hperm]
    ring
  · simp only [termSign, dif_neg hinj, Int.cast_zero, zero_mul]
    have hne : ∃ i j : Fin (2 * n), i ≠ j ∧ ord a i = ord a j := by
      by_contra hall
      apply hinj
      intro i j hij
      by_contra hne'
      exact hall ⟨i, j, hne', hij⟩
    rcases hne with ⟨i, j, hij, hoij⟩
    have hdet0 : Matrix.det (fun r c : Fin (2 * n) => iteratedDeriv (ord a r) (w c) x) = 0 :=
      Matrix.det_zero_of_row_eq hij (by ext c; rw [hoij])
    rw [hdet0]
    ring

private theorem iteratedDeriv_monomial (k d : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => y ^ d) x = (d.descFactorial k : ℝ) * x ^ (d - k) := by
  simp [iteratedDeriv_pow]

private theorem wronskian_monomials_zero (n : ℕ) :
    wronskian n (fun j : Fin (2 * n) => fun x : ℝ => x ^ j.1) 0 =
      (superfactorial (2 * n) : ℝ) := by
  rw [wronskian]
  have hdiag : (fun i j : Fin (2 * n) => iteratedDeriv i.1 (fun x : ℝ => x ^ j.1) 0) =
      Matrix.diagonal (fun i : Fin (2 * n) => (i.1.factorial : ℝ)) := by
    ext i j
    rw [iteratedDeriv_monomial, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [Nat.descFactorial_self]
    · rw [if_neg hij]
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : j.1 - i.1 ≠ 0 := by omega
        simp [zero_pow hpos]
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
  rw [hdiag, Matrix.det_diagonal, superfactorial, Nat.cast_prod,
    ← Fin.prod_univ_eq_prod_range (fun k => (k.factorial : ℝ)) (2 * n)]

private theorem revStepSum_succ (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) {k : ℕ}
    (hk : k < 2 * n) :
    revStepSum n σ (k + 1) = revStepSum n σ k + (σ (⟨k, hk⟩ : Fin (2 * n)).rev).1 := by
  rw [revStepSum, revStepSum,
    ← Finset.add_sum_erase Finset.univ
      (fun j : Fin (2 * n) => if j.1 < k + 1 then (σ j.rev).1 else 0)
      (Finset.mem_univ ⟨k, hk⟩),
    ← Finset.add_sum_erase Finset.univ
      (fun j : Fin (2 * n) => if j.1 < k then (σ j.rev).1 else 0)
      (Finset.mem_univ ⟨k, hk⟩)]
  simp only [Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.1 ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hiff : (j.1 < k + 1) ↔ (j.1 < k) := by omega
  simp [hiff]

private theorem revStepSum_full (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) :
    revStepSum n σ (2 * n) = n * (2 * n - 1) := by
  have h1 : revStepSum n σ (2 * n) = ∑ j : Fin (2 * n), (σ (Fin.revPerm j)).1 := by
    simp only [revStepSum, Fin.revPerm_apply]
    exact Finset.sum_congr rfl fun j _ => if_pos j.2
  rw [h1, Equiv.sum_comp Fin.revPerm (fun j : Fin (2 * n) => (σ j).1),
    Equiv.sum_comp σ (fun i : Fin (2 * n) => i.1),
    Fin.sum_univ_eq_sum_range (fun k => k) (2 * n)]
  have h2 := sum_range_eq (2 * n)
  have h3 : 2 * (n * (2 * n - 1)) = 2 * n * (2 * n - 1) := by ring
  omega

private theorem mem_lateGrowingPerms_iff (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) :
    σ ∈ lateGrowingPerms n ↔
      (∀ i : Fin (2 * n), i.1 = 0 → (σ i).1 = 0) ∧
      ∀ k ∈ Finset.Icc 1 (2 * n - 1), n ≤ lateExcess n σ k := by
  simp only [lateGrowingPerms, Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
  intro _
  constructor
  · intro h k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    simpa [Nat.sub_add_cancel hk1] using h ⟨k - 1, by omega⟩
  · intro h k
    exact h (k.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := k.2; omega⟩)

private theorem lateGrowing_iff_excess {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (2 * n))) :
    σ ∈ lateGrowingPerms n ↔ ∀ k ∈ Finset.Icc 1 (2 * n - 1), n ≤ lateExcess n σ k := by
  rw [mem_lateGrowingPerms_iff]
  constructor
  · exact fun h => h.2
  · intro hall
    refine ⟨fun i hi => ?_, hall⟩
    have hmem : 2 * n - 1 ∈ Finset.Icc 1 (2 * n - 1) := by
      rw [Finset.mem_Icc]; omega
    have hlast := hall (2 * n - 1) hmem
    have hklt : 2 * n - 1 < 2 * n := by omega
    have hfull := revStepSum_succ n σ hklt
    have hsub : 2 * n - 1 + 1 = 2 * n := by omega
    rw [hsub, revStepSum_full] at hfull
    have hrev : (⟨2 * n - 1, hklt⟩ : Fin (2 * n)).rev = i := by
      ext; simp [Fin.rev, hi]; omega
    rw [hrev] at hfull
    simp only [lateExcess] at hlast
    have hmul : (2 * n - 1 - 1) * n + n = n * (2 * n - 1) := by
      cases n with
      | zero => omega
      | succ n' =>
        have h1 : 2 * (n' + 1) - 1 = 2 * n' + 1 := by omega
        rw [h1, Nat.add_sub_cancel]; ring
    omega

private theorem monomial_tail_eval {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (2 * n))) :
    ∀ (k : ℕ), (hk : k ≤ 2 * n) →
      weightedDerivComp n
        ((List.ofFn fun i : Fin (2 * n) => fun x : ℝ => x ^ (σ i).1).drop (2 * n - k))
        (fun x : ℝ => x ^ n) =
      if ∀ r ∈ Finset.Icc 1 (k - 1), n ≤ lateExcess n σ r then
        fun x : ℝ =>
          ((if k = 0 then (1 : ℝ) else (n.factorial : ℝ)) *
            ∏ r ∈ Finset.Icc 1 (k - 1), ((lateExcess n σ r).descFactorial n : ℝ)) *
            x ^ (if k = 0 then n else lateExcess n σ k)
      else fun _ => 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    ext x
    have hdrop0 :
        (List.ofFn fun i : Fin (2 * n) => fun x : ℝ => x ^ (σ i).1).drop (2 * n - 0) = [] := by
      simp
    rw [hdrop0, weightedDerivComp]
    have hc : ∀ r ∈ Finset.Icc 1 0, n ≤ lateExcess n σ r := by simp
    rw [Nat.zero_sub, if_pos hc]
    simp
  | succ k ih =>
    intro hk
    have hklt : k < 2 * n := by omega
    have hdrop :
        (List.ofFn fun i : Fin (2 * n) => fun x : ℝ => x ^ (σ i).1).drop (2 * n - (k + 1)) =
        (fun x : ℝ => x ^ (σ (⟨k, hklt⟩ : Fin (2 * n)).rev).1) ::
          (List.ofFn fun i : Fin (2 * n) => fun x : ℝ => x ^ (σ i).1).drop (2 * n - k) := by
      have hidx : 2 * n - (k + 1) <
          (List.ofFn fun i : Fin (2 * n) => fun x : ℝ => x ^ (σ i).1).length := by
        simp; omega
      have hnext : 2 * n - (k + 1) + 1 = 2 * n - k := by omega
      rw [← List.cons_getElem_drop_succ (h := hidx), hnext]
      congr 1
      simp only [List.getElem_ofFn]
      have hfin : (⟨2 * n - (k + 1), by omega⟩ : Fin (2 * n)) =
          (⟨k, hklt⟩ : Fin (2 * n)).rev := by
        ext; simp [Fin.rev]
      rw [hfin]
    rw [hdrop, weightedDerivComp, ih (by omega)]
    cases k with
    | zero =>
      ext x
      have he1 : lateExcess n σ 1 = (σ (⟨0, hklt⟩ : Fin (2 * n)).rev).1 := by
        have hs := revStepSum_succ n σ hklt
        have hs0 : revStepSum n σ 0 = 0 := by simp [revStepSum]
        rw [lateExcess, hs, hs0]
        simp
      have hcond : ∀ r ∈ Finset.Icc 1 0, n ≤ lateExcess n σ r := by simp
      simp only [Nat.zero_sub, Nat.add_sub_cancel]
      rw [if_pos hcond, if_pos hcond]
      simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty,
        mul_one, ↓reduceIte, one_mul, if_neg Nat.one_ne_zero, he1]
      rw [iteratedDeriv_monomial, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      ring
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      by_cases hprev : ∀ r ∈ Finset.Icc 1 k', n ≤ lateExcess n σ r
      · rw [if_pos hprev]
        have hiff : (∀ r ∈ Finset.Icc 1 (k' + 1), n ≤ lateExcess n σ r) ↔
            n ≤ lateExcess n σ (k' + 1) := by
          constructor
          · intro h; exact h (k' + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          · intro hlast r hr
            rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
            rcases eq_or_lt_of_le hr2 with rfl | hlt
            · exact hlast
            · exact hprev r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
        by_cases hcur : n ≤ lateExcess n σ (k' + 1)
        · rw [if_pos (hiff.mpr hcur)]
          ext x
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_monomial]
          have hprod : ∏ r ∈ Finset.Icc 1 (k' + 1),
              ((lateExcess n σ r).descFactorial n : ℝ) =
              (∏ r ∈ Finset.Icc 1 k', ((lateExcess n σ r).descFactorial n : ℝ)) *
                ((lateExcess n σ (k' + 1)).descFactorial n : ℝ) := by
            have hins : Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Icc 1 k') := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : k' + 1 ∉ Finset.Icc 1 k' := by simp
            rw [hins, Finset.prod_insert hnot, mul_comm]
          have hexp : (σ (⟨k' + 1, hklt⟩ : Fin (2 * n)).rev).1 +
              (lateExcess n σ (k' + 1) - n) = lateExcess n σ (k' + 2) := by
            have hs := revStepSum_succ n σ hklt
            have hge : k' * n + n ≤ revStepSum n σ (k' + 1) := by
              rw [lateExcess, Nat.add_sub_cancel] at hcur; omega
            have hmul : (k' + 1) * n = k' * n + n := Nat.succ_mul k' n
            have hsub2 : k' + 2 - 1 = k' + 1 := by omega
            rw [lateExcess, lateExcess, Nat.add_sub_cancel, hsub2, hs, hmul]
            omega
          rw [hprod, ← hexp, pow_add]
          ring
        · rw [if_neg (fun h => hcur (hiff.mp h))]
          ext x
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_monomial,
            Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hcur)]
          ring
      · have hnot : ¬ ∀ r ∈ Finset.Icc 1 (k' + 1), n ≤ lateExcess n σ r := fun h =>
          hprev fun r hr => h r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
            le_trans (Finset.mem_Icc.mp hr).2 (Nat.le_succ k')⟩)
        rw [if_neg hprev, if_neg hnot]
        ext x
        simp

private theorem int_wronskian_mul_superfactorial {n : ℕ} (hn : 1 ≤ n) {a : ℤ}
    (ha : ∀ (w : Fin (2 * n) → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ i : Fin (2 * n), ContDiff ℝ (⊤ : ℕ∞) (w i)) →
      ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x : ℝ, alternatingDiffOp n w f x = (a : ℝ) * wronskian n w x * iteratedDeriv n f x) :
    a * (superfactorial (2 * n) : ℤ) = lateGrowingRawSum n := by
  have hspec := ha (fun j x => x ^ j.1) (fun x => x ^ n)
    (fun j => contDiff_id.pow j.1) (contDiff_id.pow n) 0
  rw [wronskian_monomials_zero, iteratedDeriv_monomial, Nat.descFactorial_self,
    Nat.sub_self, pow_zero, mul_one] at hspec
  have hlhs : alternatingDiffOp n (fun j x => x ^ j.1) (fun x => x ^ n) 0 =
      (lateGrowingRawSum n : ℝ) * (n.factorial : ℝ) := by
    rw [alternatingDiffOp, lateGrowingRawSum, Int.cast_sum, Finset.sum_mul]
    have hterm : ∀ σ : Equiv.Perm (Fin (2 * n)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          weightedDerivComp n (List.ofFn fun i : Fin (2 * n) => fun x : ℝ => x ^ (σ i).1)
            (fun x : ℝ => x ^ n) 0 =
        if σ ∈ lateGrowingPerms n then
          (((Equiv.Perm.sign σ : ℤ) *
            ∏ k ∈ Finset.Icc 1 (2 * n - 1),
              ((lateExcess n σ k).descFactorial n : ℤ) : ℤ) : ℝ) * (n.factorial : ℝ)
        else 0 := by
      intro σ
      have hm := congrFun (monomial_tail_eval hn σ (2 * n) le_rfl) 0
      simp only [Nat.sub_self, List.drop_zero] at hm
      rw [hm]
      have hiff := lateGrowing_iff_excess hn σ
      by_cases hσ : ∀ k ∈ Finset.Icc 1 (2 * n - 1), n ≤ lateExcess n σ k
      · rw [if_pos hσ, if_pos (hiff.mpr hσ)]
        have h2n0 : 2 * n ≠ 0 := by omega
        have he2n : lateExcess n σ (2 * n) = 0 := by
          rw [lateExcess, revStepSum_full, mul_comm]
          exact Nat.sub_self _
        simp only [h2n0, ↓reduceIte, he2n, pow_zero, mul_one, Int.cast_mul, Int.cast_prod,
          Int.cast_natCast]
        ring
      · rw [if_neg hσ, if_neg (fun h => hσ (hiff.mp h)), mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hlhs] at hspec
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hreal : ((lateGrowingRawSum n : ℤ) : ℝ) = ((a * (superfactorial (2 * n) : ℤ) : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ hfac hspec
  exact (Int.cast_injective hreal).symm

/-! ## Section 2: Positive-root factorization, balanced interval choices, and positivity -/

private theorem exp_tail_eval (n : ℕ) (v : Fin (2 * n) → ℝ) (μ : ℝ) :
    ∀ (k : ℕ), k ≤ 2 * n →
      weightedDerivComp n
        ((List.ofFn fun i : Fin (2 * n) => fun x : ℝ => Real.exp (v i * x)).drop (2 * n - k))
        (fun x : ℝ => Real.exp (μ * x)) =
      fun x : ℝ =>
      (if k = 0 then 1 else μ ^ n) * (∏ r ∈ Finset.Icc 1 (k - 1),
          (μ + ∑ j : Fin (2 * n), if 2 * n - r ≤ j.1 then v j else 0) ^ n) *
        Real.exp ((μ + ∑ j : Fin (2 * n), if 2 * n - k ≤ j.1 then v j else 0) * x) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hnot : ∀ j : Fin (2 * n), ¬ 2 * n ≤ j.1 := fun j => Nat.not_le_of_lt j.2
    have hdrop0 :
        (List.ofFn fun i : Fin (2 * n) => fun x : ℝ => Real.exp (v i * x)).drop (2 * n - 0) =
        [] := by simp
    ext x
    rw [hdrop0, weightedDerivComp]
    simp [hnot]
  | succ k ih =>
    intro hk
    have hklt : k < 2 * n := by omega
    have hdrop :
        (List.ofFn fun i : Fin (2 * n) => fun x : ℝ => Real.exp (v i * x)).drop
          (2 * n - (k + 1)) =
        (fun x : ℝ => Real.exp (v ⟨2 * n - (k + 1), by omega⟩ * x)) ::
          (List.ofFn fun i : Fin (2 * n) => fun x : ℝ => Real.exp (v i * x)).drop (2 * n - k) := by
      have hidx : 2 * n - (k + 1) <
          (List.ofFn fun i : Fin (2 * n) => fun x : ℝ => Real.exp (v i * x)).length := by
        simp; omega
      have hnext : 2 * n - (k + 1) + 1 = 2 * n - k := by omega
      rw [← List.cons_getElem_drop_succ (h := hidx), hnext]
      simp
    rw [hdrop, weightedDerivComp, ih (by omega)]
    have hsum_step :
        v ⟨2 * n - (k + 1), by omega⟩ +
          (∑ j : Fin (2 * n), if 2 * n - k ≤ j.1 then v j else 0) =
        ∑ j : Fin (2 * n), if 2 * n - (k + 1) ≤ j.1 then v j else 0 := by
      let idx : Fin (2 * n) := ⟨2 * n - (k + 1), by omega⟩
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin (2 * n) => if 2 * n - (k + 1) ≤ j.1 then v j else 0)
        (Finset.mem_univ idx)]
      have h0 : (if 2 * n - (k + 1) ≤ idx.1 then v idx else 0) = v idx := if_pos le_rfl
      rw [h0]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin (2 * n) => if 2 * n - k ≤ j.1 then v j else 0)
        (Finset.mem_univ idx)]
      have h1 : (if 2 * n - k ≤ idx.1 then v idx else 0) = 0 :=
        if_neg (by simp only [idx]; omega)
      rw [h1, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjne : j.1 ≠ 2 * n - (k + 1) := fun h =>
        (Finset.mem_erase.mp hj).1 (Fin.ext h)
      by_cases hge : 2 * n - k ≤ j.1
      · rw [if_pos hge, if_pos (by omega)]
      · rw [if_neg hge, if_neg (by omega)]
    ext x
    rw [iteratedDeriv_const_mul_field]
    have hexpd := congrFun (iteratedDeriv_exp_const_mul n
      (μ + ∑ j : Fin (2 * n), if 2 * n - k ≤ j.1 then v j else 0)) x
    rw [hexpd]
    have hexp_mul :
        Real.exp (v ⟨2 * n - (k + 1), by omega⟩ * x) *
          Real.exp ((μ + ∑ j : Fin (2 * n), if 2 * n - k ≤ j.1 then v j else 0) * x) =
        Real.exp ((μ + ∑ j : Fin (2 * n), if 2 * n - (k + 1) ≤ j.1 then v j else 0) * x) := by
      rw [← Real.exp_add, ← hsum_step]
      congr 1
      ring
    cases k with
    | zero =>
      have hnot : ∀ j : Fin (2 * n), ¬ 2 * n ≤ j.1 := fun j => Nat.not_le_of_lt j.2
      simp only [↓reduceIte, Nat.zero_add, Nat.one_ne_zero, Nat.sub_self, Nat.sub_zero,
        hnot, Finset.sum_const_zero, add_zero, one_mul] at hexp_mul ⊢
      have hemp : Finset.Icc 1 0 = ∅ := by simp
      simp only [hemp, Finset.prod_empty, mul_one]
      rw [← hexp_mul]
      ring
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hprod :
          ∏ r ∈ Finset.Icc 1 (k' + 1),
            (μ + ∑ j : Fin (2 * n), if 2 * n - r ≤ j.1 then v j else 0) ^ n =
          (∏ r ∈ Finset.Icc 1 k',
            (μ + ∑ j : Fin (2 * n), if 2 * n - r ≤ j.1 then v j else 0) ^ n) *
          (μ + ∑ j : Fin (2 * n), if 2 * n - (k' + 1) ≤ j.1 then v j else 0) ^ n := by
        have hins : Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Icc 1 k') := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k' + 1 ∉ Finset.Icc 1 k' := by simp
        rw [hins, Finset.prod_insert hnot, mul_comm]
      simp only [Nat.add_sub_cancel]
      rw [hprod]
      calc
        Real.exp (v ⟨2 * n - (k' + 2), by omega⟩ * x) *
            (μ ^ n * (∏ r ∈ Finset.Icc 1 k',
              (μ + ∑ j : Fin (2 * n), if 2 * n - r ≤ j.1 then v j else 0) ^ n) *
            ((μ + ∑ j : Fin (2 * n), if 2 * n - (k' + 1) ≤ j.1 then v j else 0) ^ n *
              Real.exp ((μ + ∑ j : Fin (2 * n),
                if 2 * n - (k' + 1) ≤ j.1 then v j else 0) * x))) =
          (μ ^ n * ((∏ r ∈ Finset.Icc 1 k',
              (μ + ∑ j : Fin (2 * n), if 2 * n - r ≤ j.1 then v j else 0) ^ n) *
            (μ + ∑ j : Fin (2 * n), if 2 * n - (k' + 1) ≤ j.1 then v j else 0) ^ n)) *
          (Real.exp (v ⟨2 * n - (k' + 2), by omega⟩ * x) *
            Real.exp ((μ + ∑ j : Fin (2 * n),
              if 2 * n - (k' + 1) ≤ j.1 then v j else 0) * x)) := by ring
        _ = _ := by rw [hexp_mul]

private theorem int_exp_vandermonde {n : ℕ} (hn : 1 ≤ n) {a : ℤ}
    (ha : ∀ (w : Fin (2 * n) → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ i : Fin (2 * n), ContDiff ℝ (⊤ : ℕ∞) (w i)) →
      ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x : ℝ, alternatingDiffOp n w f x = (a : ℝ) * wronskian n w x * iteratedDeriv n f x)
    (v : Fin (2 * n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (2 * n)), (Equiv.Perm.sign σ : ℤ) *
      ∏ k ∈ Finset.Icc 1 (2 * n - 1),
        (∑ j : Fin (2 * n), if k ≤ j.1 then v (σ j) else 0) ^ n =
    (a : ℝ) * ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  let L : ℝ → ℝ := fun μ =>
    ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ k ∈ Finset.Icc 1 (2 * n - 1),
        (μ + ∑ j : Fin (2 * n), if k ≤ j.1 then v (σ j) else 0) ^ n
  let R : ℝ := (a : ℝ) * ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, (v j - v i)
  have hne : ∀ μ : ℝ, μ ≠ 0 → L μ = R := by
    intro μ hμ
    have hspec := ha (fun j x => Real.exp (v j * x)) (fun x => Real.exp (μ * x))
      (fun j => Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)) 0
    have hwr : wronskian n (fun j x => Real.exp (v j * x)) 0 =
        ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, (v j - v i) := by
      rw [wronskian]
      have hmat : (fun i j : Fin (2 * n) =>
          iteratedDeriv i.1 (fun x : ℝ => Real.exp (v j * x)) 0) =
          (Matrix.vandermonde v).transpose := by
        ext i j
        rw [congrFun (iteratedDeriv_exp_const_mul i.1 (v j)) 0]
        simp [Matrix.vandermonde]
      rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]
    have hdf : iteratedDeriv n (fun x : ℝ => Real.exp (μ * x)) 0 = μ ^ n := by
      rw [congrFun (iteratedDeriv_exp_const_mul n μ) 0]; simp
    have hop : alternatingDiffOp n (fun j x => Real.exp (v j * x))
        (fun x => Real.exp (μ * x)) 0 = L μ * μ ^ n := by
      rw [alternatingDiffOp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have ht := congrFun (exp_tail_eval n (fun i => v (σ i)) μ (2 * n) le_rfl) 0
      have h2n0 : 2 * n ≠ 0 := by omega
      simp only [h2n0, ↓reduceIte, Nat.sub_self, List.drop_zero, mul_zero,
        Real.exp_zero, mul_one] at ht
      rw [ht]
      have hbij : ∏ r ∈ Finset.Icc 1 (2 * n - 1),
          (μ + ∑ j : Fin (2 * n), if 2 * n - r ≤ j.1 then v (σ j) else 0) ^ n =
          ∏ k ∈ Finset.Icc 1 (2 * n - 1),
            (μ + ∑ j : Fin (2 * n), if k ≤ j.1 then v (σ j) else 0) ^ n := by
        refine Finset.prod_bij (fun r _ => 2 * n - r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Icc] at hr₁ hr₂; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          exact ⟨2 * n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij]
      ring
    rw [hop, hwr, hdf] at hspec
    exact mul_right_cancel₀ (pow_ne_zero n hμ) hspec
  have hcont : Continuous L := by
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
    exact continuous_finsetProd _ fun k _ => (continuous_id.add continuous_const).pow n
  have hseq : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have ht1 : Filter.Tendsto (fun m : ℕ => L (((m + 1 : ℕ) : ℝ)⁻¹)) Filter.atTop (nhds (L 0)) :=
    (hcont.tendsto 0).comp hseq
  have ht2 : Filter.Tendsto (fun m : ℕ => L (((m + 1 : ℕ) : ℝ)⁻¹)) Filter.atTop (nhds R) := by
    have heq : (fun m : ℕ => L (((m + 1 : ℕ) : ℝ)⁻¹)) = fun _ => R := by
      ext m
      exact hne _ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
    rw [heq]
    exact tendsto_const_nhds
  have h0 : L 0 = R := tendsto_nhds_unique ht1 ht2
  simpa [L, R] using h0

private theorem prod_vandermonde_nat (M : ℕ) :
    ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, ((j.1 : ℚ) - (i.1 : ℚ)) = (superfactorial M : ℚ) := by
  induction M with
  | zero => simp [superfactorial]
  | succ M ih =>
    rw [superfactorial, Finset.prod_range_succ, Nat.cast_mul, ← superfactorial, ← ih,
      Fin.prod_univ_castSucc]
    have hlast : ∏ j ∈ Finset.Ioi (Fin.last M), ((j.1 : ℚ) - ((Fin.last M).1 : ℚ)) = 1 := by
      have hemp : Finset.Ioi (Fin.last M) = ∅ := by
        ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]
        exact not_lt.mpr (Fin.le_last j)
      rw [hemp, Finset.prod_empty]
    rw [hlast, mul_one]
    have hsplit : ∀ i : Fin M,
        ∏ j ∈ Finset.Ioi i.castSucc, ((j.1 : ℚ) - (i.1 : ℚ)) =
          (∏ j ∈ Finset.Ioi i, ((j.1 : ℚ) - (i.1 : ℚ))) * ((M : ℚ) - (i.1 : ℚ)) := by
      intro i
      have hins : Finset.Ioi i.castSucc =
          insert (Fin.last M) ((Finset.Ioi i).image Fin.castSucc) := by
        ext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [Fin.castSucc_lt_last]
        · simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image,
            Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj, exists_eq_right,
            (Fin.castSucc_lt_last k).ne, false_or]
      have hnot : Fin.last M ∉ (Finset.Ioi i).image Fin.castSucc := by
        intro h
        rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
        exact (Fin.castSucc_lt_last k).ne hk
      rw [hins, Finset.prod_insert hnot,
        Finset.prod_image fun _ _ _ _ h => Fin.castSucc_inj.mp h]
      simp [Fin.val_last, mul_comm]
    simp_rw [Fin.val_castSucc, hsplit]
    rw [Finset.prod_mul_distrib]
    congr 1
    have hfac : ∀ K : ℕ, ∏ i ∈ Finset.range K, ((K : ℚ) - (i : ℚ)) = (K.factorial : ℚ) := by
      intro K
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [Finset.prod_range_succ', Nat.factorial_succ, Nat.cast_mul, ← ihK]
        simp only [Nat.cast_zero, sub_zero, Nat.cast_succ, add_sub_add_right_eq_sub, mul_comm]
    rw [Fin.prod_univ_eq_prod_range (fun i => (M : ℚ) - (i : ℚ)) M, hfac]

private theorem linear_pow_div_factorial {m : ℕ} (s : Finset (Fin m)) (c : ℚ) (d : ℕ) :
    MvPolynomial.C (c ^ d / (d.factorial : ℚ)) *
      (∑ k ∈ s, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ)) ^ d =
    ∑ α ∈ (Fintype.piFinset fun k : Fin m =>
        if k ∈ s then Finset.range (d + 1) else {0}).filter (fun α => ∑ k : Fin m, α k = d),
      MvPolynomial.C (∏ k : Fin m, c ^ α k / ((α k).factorial : ℚ)) *
        ∏ k : Fin m, MvPolynomial.X k ^ α k := by
  induction d with
  | zero =>
    have hset : ((Fintype.piFinset fun k : Fin m =>
        if k ∈ s then Finset.range 1 else {0}).filter
        (fun α : Fin m → ℕ => ∑ k : Fin m, α k = 0)) = {fun _ => 0} := by
      ext α
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro h
        ext k
        exact (Finset.sum_eq_zero_iff.mp h.2) k (Finset.mem_univ k)
      · rintro rfl
        refine ⟨fun k => ?_, by simp⟩
        by_cases hk : k ∈ s <;> simp [hk]
    rw [hset]
    simp
  | succ d ih =>
    have hstep : MvPolynomial.C (c ^ (d + 1) / ((d + 1).factorial : ℚ)) *
        (∑ k ∈ s, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ)) ^ (d + 1) =
        MvPolynomial.C (c / ((d + 1 : ℕ) : ℚ)) *
          (MvPolynomial.C (c ^ d / (d.factorial : ℚ)) *
            (∑ k ∈ s, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ)) ^ d) *
          (∑ k ∈ s, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ)) := by
      have hc_eq : c ^ (d + 1) / ((d + 1).factorial : ℚ) =
          (c / ((d + 1 : ℕ) : ℚ)) * (c ^ d / (d.factorial : ℚ)) := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
        field_simp
      rw [hc_eq, map_mul, pow_succ]
      ring
    rw [hstep, ih]
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    let Sd := (Fintype.piFinset fun k : Fin m =>
      if k ∈ s then Finset.range (d + 1) else {0}).filter (fun α => ∑ k : Fin m, α k = d)
    let Sd1 := (Fintype.piFinset fun k : Fin m =>
      if k ∈ s then Finset.range (d + 2) else {0}).filter (fun α => ∑ k : Fin m, α k = d + 1)
    change ∑ α ∈ Sd,
        MvPolynomial.C (c / ((d + 1 : ℕ) : ℚ)) *
          (MvPolynomial.C (∏ k : Fin m, c ^ α k / ((α k).factorial : ℚ)) *
            ∏ k : Fin m, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ) ^ α k) *
          (∑ j ∈ s, MvPolynomial.X j) = _
    have hlhs : ∑ α ∈ Sd,
        MvPolynomial.C (c / ((d + 1 : ℕ) : ℚ)) *
          (MvPolynomial.C (∏ k : Fin m, c ^ α k / ((α k).factorial : ℚ)) *
            ∏ k : Fin m, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ) ^ α k) *
          (∑ j ∈ s, MvPolynomial.X j) =
        ∑ β ∈ Sd1, ∑ j ∈ s.filter (fun j => 0 < β j),
          MvPolynomial.C (((β j : ℚ) / ((d + 1 : ℕ) : ℚ)) *
            ∏ k : Fin m, c ^ β k / ((β k).factorial : ℚ)) *
            ∏ k : Fin m, MvPolynomial.X k ^ β k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma' Sd (fun _ => s),
        Finset.sum_sigma' Sd1 (fun β => s.filter fun j => 0 < β j)]
      refine Finset.sum_bij (fun p _ =>
        ⟨Function.update p.1 p.2 (p.1 p.2 + 1), p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨α, j⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hα, hj⟩
        rcases Finset.mem_filter.mp hα with ⟨hαpi, hαsum⟩
        dsimp only at hαpi hαsum hj ⊢
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · dsimp only
          rw [Fintype.mem_piFinset] at hαpi ⊢
          intro k
          by_cases hkj : k = j
          · subst hkj
            have hk := hαpi k
            simp only [hj, ↓reduceIte, Function.update_self, Finset.mem_range] at hk ⊢
            omega
          · have hk := hαpi k
            rw [Function.update_of_ne hkj]
            by_cases hks : k ∈ s
            · simp only [hks, ↓reduceIte, Finset.mem_range] at hk ⊢; omega
            · simpa [hks] using hk
        · dsimp only
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
          have her : ∑ k ∈ Finset.univ.erase j, Function.update α j (α j + 1) k =
              ∑ k ∈ Finset.univ.erase j, α k :=
            Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
          rw [her]
          have htot := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
          omega
        · dsimp only; exact Finset.mem_filter.mpr ⟨hj, by simp⟩
      · rintro ⟨α₁, j₁⟩ hp₁ ⟨α₂, j₂⟩ hp₂ heq
        dsimp only at heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨hupd, rfl⟩
        ext k
        · by_cases hkj : k = j₁
          · subst hkj
            have h : α₁ k + 1 = α₂ k + 1 := by
              simpa only [Function.update_self] using congrFun hupd k
            exact Nat.succ.inj h
          · have h := congrFun hupd k
            simpa [Function.update_of_ne hkj] using h
        · rfl
      · rintro ⟨β, j⟩ hq
        rcases Finset.mem_sigma.mp hq with ⟨hβ, hjf⟩
        rcases Finset.mem_filter.mp hβ with ⟨hβpi, hβsum⟩
        rcases Finset.mem_filter.mp hjf with ⟨hjs, hjpos⟩
        dsimp only at hβpi hβsum hjs hjpos
        refine ⟨⟨Function.update β j (β j - 1), j⟩, Finset.mem_sigma.mpr ⟨?_, hjs⟩, ?_⟩
        · dsimp only at hβpi hβsum hjs hjpos ⊢
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩
          · rw [Fintype.mem_piFinset] at hβpi
            by_cases hkj : k = j
            · subst hkj
              have hk := hβpi k
              simp only [hjs, ↓reduceIte, Function.update_self, Finset.mem_range] at hk ⊢
              omega
            · rw [Function.update_of_ne hkj]
              by_cases hks : k ∈ s
              · have hk := hβpi k
                simp only [hks, ↓reduceIte, Finset.mem_range] at hk ⊢
                have hle : β k ≤ ∑ i : Fin m, β i :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
                have hne_sum : β j + β k ≤ d + 1 := by
                  rw [← hβsum, ← Finset.add_sum_erase Finset.univ β (Finset.mem_univ j)]
                  have hkle : β k ≤ ∑ i ∈ Finset.univ.erase j, β i :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                      (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
                  omega
                omega
              · simpa [hks] using hβpi k
          · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
            have her : ∑ k ∈ Finset.univ.erase j, Function.update β j (β j - 1) k =
                ∑ k ∈ Finset.univ.erase j, β k :=
              Finset.sum_congr rfl fun k hk =>
                Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
            rw [her]
            have htot := Finset.add_sum_erase Finset.univ β (Finset.mem_univ j)
            omega
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
          ext k
          by_cases hkj : k = j
          · subst hkj; simp; omega
          · simp [Function.update_of_ne hkj]
      · rintro ⟨α, j⟩ _
        have hc : (c / ((d + 1 : ℕ) : ℚ)) * (∏ k : Fin m, c ^ α k / ((α k).factorial : ℚ)) =
            (((Function.update α j (α j + 1) j : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)) *
              ∏ k : Fin m, c ^ (Function.update α j (α j + 1) k) /
                ((Function.update α j (α j + 1) k).factorial : ℚ) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ
              (fun k => c ^ (Function.update α j (α j + 1) k) /
                ((Function.update α j (α j + 1) k).factorial : ℚ))
              (Finset.mem_univ j)]
          simp only [Function.update_self]
          have her : ∏ k ∈ Finset.univ.erase j,
              c ^ (Function.update α j (α j + 1) k) /
                ((Function.update α j (α j + 1) k).factorial : ℚ) =
              ∏ k ∈ Finset.univ.erase j, c ^ α k / ((α k).factorial : ℚ) :=
            Finset.prod_congr rfl fun k hk => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
          rw [her, pow_succ, Nat.factorial_succ, Nat.cast_mul]
          have hne1 : ((α j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          have hne2 : ((α j).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne3 : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          field_simp
        have hx : (∏ k : Fin m, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ) ^ α k) *
            MvPolynomial.X j =
            ∏ k : Fin m, MvPolynomial.X k ^ (Function.update α j (α j + 1) k) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ
              (fun k => (MvPolynomial.X k : MvPolynomial (Fin m) ℚ) ^
                (Function.update α j (α j + 1) k))
              (Finset.mem_univ j), Function.update_self, pow_succ]
          have her : ∏ k ∈ Finset.univ.erase j,
              (MvPolynomial.X k : MvPolynomial (Fin m) ℚ) ^
                (Function.update α j (α j + 1) k) =
              ∏ k ∈ Finset.univ.erase j, MvPolynomial.X k ^ α k :=
            Finset.prod_congr rfl fun k hk => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
          rw [her]
          ring
        rw [← mul_assoc, ← map_mul, hc, mul_assoc, hx]
    rw [hlhs]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rcases Finset.mem_filter.mp hβ with ⟨hβpi, hβsum⟩
    rw [← Finset.sum_mul, ← map_sum, ← Finset.sum_mul]
    have hsum1 : ∑ j ∈ s.filter (fun j => 0 < β j), ((β j : ℚ) / ((d + 1 : ℕ) : ℚ)) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      have hnum : ∑ j ∈ s.filter (fun j => 0 < β j), (β j : ℚ) = ((d + 1 : ℕ) : ℚ) := by
        rw [← Nat.cast_sum]
        congr 1
        rw [← hβsum]
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        by_contra hne0
        apply hk
        refine Finset.mem_filter.mpr ⟨?_, Nat.pos_of_ne_zero hne0⟩
        by_contra hns
        have hmem := Fintype.mem_piFinset.mp hβpi k
        simp only [hns, ↓reduceIte, Finset.mem_singleton] at hmem
        exact hne0 hmem
      rw [hnum, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))]
    rw [hsum1, one_mul]

private theorem coeff_uniform_trunc_exp {n : ℕ} (c : Fin (2 * n) → ℚ) :
    let m := 2 * n - 1
    let N := n * m
    let μ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)
    let U : Fin (2 * n) → MvPolynomial (Fin m) ℚ :=
      fun r => ∑ k : Fin m, if k.1 < r.1 then MvPolynomial.X k else 0
    MvPolynomial.coeff μ
      (∏ r : Fin (2 * n), ∑ d ∈ Finset.range (N + 1),
        MvPolynomial.C (c r ^ d / (d.factorial : ℚ)) * U r ^ d) =
    (∏ k : Fin m, (∑ r : Fin (2 * n), if k.1 < r.1 then c r else 0) ^ n) /
      ((n.factorial : ℚ) ^ m) := by
  intro m N μ U
  let sr : Fin (2 * n) → Finset (Fin m) := fun r => Finset.univ.filter fun k => k.1 < r.1
  let tr : Fin m → Finset (Fin (2 * n)) := fun k => Finset.univ.filter fun r => k.1 < r.1
  have hU : ∀ r, U r = ∑ k ∈ sr r, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ) := by
    intro r; simp [U, sr, Finset.sum_filter]
  let rowSet : Fin (2 * n) → Finset (Fin m → ℕ) := fun r =>
    Fintype.piFinset fun k : Fin m => if k ∈ sr r then Finset.range (N + 1) else {0}
  have hrow : ∀ r : Fin (2 * n),
      ∑ d ∈ Finset.range (N + 1), MvPolynomial.C (c r ^ d / (d.factorial : ℚ)) * U r ^ d =
      ∑ α ∈ (rowSet r).filter (fun α => ∑ k : Fin m, α k ≤ N),
        MvPolynomial.C (∏ k : Fin m, c r ^ α k / ((α k).factorial : ℚ)) *
          ∏ k : Fin m, MvPolynomial.X k ^ α k := by
    intro r
    simp_rw [hU r, linear_pow_div_factorial (sr r) (c r)]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext α
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        Fintype.mem_piFinset, rowSet]
      constructor
      · rintro ⟨d, hd, hpi, hsum⟩
        refine ⟨fun k => ?_, by omega⟩
        by_cases hk : k ∈ sr r
        · have h := hpi k; simp only [hk, ↓reduceIte, Finset.mem_range] at h ⊢; omega
        · simpa [hk] using hpi k
      · rintro ⟨_, hle⟩
        refine ⟨∑ k : Fin m, α k, by omega, fun k => ?_, rfl⟩
        by_cases hk : k ∈ sr r
        · simp only [hk, ↓reduceIte, Finset.mem_range]
          have h1 : α k ≤ ∑ j : Fin m, α j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          omega
        · have h := ‹∀ a : Fin m, α a ∈ if a ∈ sr r then Finset.range (N + 1) else {0}› k
          simpa [hk] using h
    · intro d₁ _ d₂ _ hne
      refine Finset.disjoint_left.mpr fun α h₁ h₂ => hne ?_
      rw [← (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
  simp_rw [hrow]
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  let matBox : Finset (Fin (2 * n) → Fin m → ℕ) :=
    (Fintype.piFinset fun r : Fin (2 * n) =>
      (rowSet r).filter (fun α => ∑ k : Fin m, α k ≤ N)).filter
      (fun A => ∀ k : Fin m, ∑ r : Fin (2 * n), A r k = n)
  have hprod_term : ∀ A : Fin (2 * n) → Fin m → ℕ,
      MvPolynomial.coeff μ (∏ r : Fin (2 * n),
        (MvPolynomial.C (∏ k : Fin m, c r ^ A r k / ((A r k).factorial : ℚ)) *
          ∏ k : Fin m, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ) ^ A r k)) =
      if ∀ k : Fin m, ∑ r : Fin (2 * n), A r k = n then
        ∏ r : Fin (2 * n), ∏ k : Fin m, c r ^ A r k / ((A r k).factorial : ℚ)
      else 0 := by
    intro A
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.coeff_C_mul]
    have hxprod : ∏ r : Fin (2 * n),
        ∏ k : Fin m, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ) ^ A r k =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun k : Fin m => ∑ r : Fin (2 * n), A r k) 1 := by
      rw [Finset.prod_comm]
      simp_rw [Finset.prod_pow_eq_pow_sum]
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    rw [hxprod, MvPolynomial.coeff_monomial]
    have heq_iff :
        (Finsupp.equivFunOnFinite.symm fun k : Fin m => ∑ r : Fin (2 * n), A r k) = μ ↔
        ∀ k : Fin m, ∑ r : Fin (2 * n), A r k = n := by
      constructor
      · intro h k
        have hk := congrFun (congrArg Finsupp.equivFunOnFinite h) k
        simpa [μ] using hk
      · intro h
        apply Finsupp.equivFunOnFinite.injective
        ext k; simpa [μ] using h k
    by_cases hall : ∀ k : Fin m, ∑ r : Fin (2 * n), A r k = n
    · rw [if_pos (heq_iff.mpr hall), if_pos hall, mul_one]
    · rw [if_neg (fun h => hall (heq_iff.mp h)), if_neg hall, mul_zero]
  have hpi_eq :
      (∑ A ∈ Fintype.piFinset (fun r : Fin (2 * n) =>
          (rowSet r).filter (fun α => ∑ k : Fin m, α k ≤ N)),
        MvPolynomial.coeff μ (∏ r : Fin (2 * n),
          (MvPolynomial.C (∏ k : Fin m, c r ^ A r k / ((A r k).factorial : ℚ)) *
            ∏ k : Fin m, MvPolynomial.X k ^ A r k))) =
      ∑ B ∈ Fintype.piFinset (fun k : Fin m =>
          (Fintype.piFinset fun r : Fin (2 * n) =>
            if r ∈ tr k then Finset.range (n + 1) else {0}).filter
            (fun β => ∑ r : Fin (2 * n), β r = n)),
        ∏ k : Fin m, ∏ r : Fin (2 * n), c r ^ B k r / ((B k r).factorial : ℚ) := by
    simp_rw [hprod_term]
    rw [← Finset.sum_filter]
    have hcomm : ∑ A ∈ matBox,
        ∏ r : Fin (2 * n), ∏ k : Fin m, c r ^ A r k / ((A r k).factorial : ℚ) =
        ∑ A ∈ matBox,
        ∏ k : Fin m, ∏ r : Fin (2 * n), c r ^ A r k / ((A r k).factorial : ℚ) :=
      Finset.sum_congr rfl fun A _ => Finset.prod_comm
    rw [hcomm]
    refine Finset.sum_bij (fun A _ k r => A r k) ?_ ?_ ?_ ?_
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hApi, hAcol⟩
      rw [Fintype.mem_piFinset] at hApi ⊢
      intro k
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => ?_, hAcol k⟩
      have hr := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (hApi r)).1 k
      have hmem : (r ∈ tr k) ↔ (k ∈ sr r) := by simp [sr, tr]
      by_cases hkr : r ∈ tr k
      · simp only [hkr, ↓reduceIte, Finset.mem_range]
        have hle : A r k ≤ ∑ i : Fin (2 * n), A i k :=
          Finset.single_le_sum (f := fun i => A i k)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        rw [hAcol k] at hle; omega
      · have hnk : k ∉ sr r := fun h => hkr (hmem.mpr h)
        simpa [hkr, hnk] using hr
    · intro A₁ _ A₂ _ h; ext r k; exact congrFun (congrFun h k) r
    · intro B hB
      rw [Fintype.mem_piFinset] at hB
      refine ⟨fun r k => B k r, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => ?_,
        fun k => (Finset.mem_filter.mp (hB k)).2⟩, rfl⟩
      have htot : ∑ k : Fin m, B k r ≤ N := by
        calc ∑ k : Fin m, B k r
            ≤ ∑ k : Fin m, ∑ i : Fin (2 * n), B k i :=
              Finset.sum_le_sum fun k _ =>
                Finset.single_le_sum (f := fun i => B k i)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          _ = ∑ _k : Fin m, n :=
              Finset.sum_congr rfl fun k _ => (Finset.mem_filter.mp (hB k)).2
          _ = N := by simp [N, mul_comm]
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, htot⟩
      have hk := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (hB k)).1 r
      by_cases hkr : k ∈ sr r
      · simp only [hkr, ↓reduceIte, Finset.mem_range]
        have h1 : B k r ≤ ∑ j : Fin m, B j r :=
          Finset.single_le_sum (f := fun j => B j r)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        omega
      · have hnr : r ∉ tr k := by
          simpa only [sr, tr, Finset.mem_filter, Finset.mem_univ, true_and] using hkr
        simpa [hkr, hnr] using hk
    · intro _ _; rfl
  have hpus := (Finset.prod_univ_sum
    (fun k : Fin m => (Fintype.piFinset fun r : Fin (2 * n) =>
      if r ∈ tr k then Finset.range (n + 1) else {0}).filter
      (fun β => ∑ r : Fin (2 * n), β r = n))
    (fun _ (β : Fin (2 * n) → ℕ) =>
      ∏ r : Fin (2 * n), c r ^ β r / ((β r).factorial : ℚ))).symm
  have hpowm : (n.factorial : ℚ) ^ m = ∏ _ : Fin m, (n.factorial : ℚ) := by simp
  rw [hpi_eq, hpus, hpowm, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hcol :
      (∑ r : Fin (2 * n), if k.1 < r.1 then c r else 0) ^ n / (n.factorial : ℚ) =
      ∑ β ∈ (Fintype.piFinset fun r : Fin (2 * n) =>
          if r ∈ tr k then Finset.range (n + 1) else {0}).filter
          (fun β => ∑ r : Fin (2 * n), β r = n),
        ∏ r : Fin (2 * n), c r ^ β r / ((β r).factorial : ℚ) := by
    have hmv := congrArg (MvPolynomial.eval c)
      (linear_pow_div_factorial (tr k) (1 : ℚ) n)
    simp only [one_pow, map_mul, MvPolynomial.eval_C, map_pow, map_sum,
      MvPolynomial.eval_X, map_prod] at hmv
    have hsum_tr : ∑ r ∈ tr k, c r = ∑ r : Fin (2 * n), if k.1 < r.1 then c r else 0 := by
      simp [tr, Finset.sum_filter]
    rw [hsum_tr, mul_comm, ← div_eq_mul_one_div] at hmv
    rw [hmv]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => by ring
  exact hcol.symm

private theorem coeff_eq_zero_of_homog_ne {m : ℕ} {P : MvPolynomial (Fin m) ℚ} {D : ℕ}
    (hP : ∀ ν ∈ P.support, (∑ k : Fin m, ν k) = D)
    {μ : Fin m →₀ ℕ} (hne : (∑ k : Fin m, μ k) ≠ D) :
    MvPolynomial.coeff μ P = 0 := by
  by_contra hc
  exact hne (hP μ (MvPolynomial.mem_support_iff.mpr hc))

private theorem support_prod_linear_pow {m M : ℕ} (s : Fin M → Finset (Fin m))
    (d : Fin M → ℕ) :
    ∀ ν ∈ (∏ r : Fin M,
      (∑ k ∈ s r, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ)) ^ d r).support,
      (∑ k : Fin m, ν k) = ∑ r : Fin M, d r := by
  have h1 : ∀ (t : Finset (Fin m)) (ν : Fin m →₀ ℕ),
      ν ∈ (∑ k ∈ t, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ)).support →
      (∑ k : Fin m, ν k) = 1 := by
    intro t ν hν
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hν) with ⟨k, _, hk⟩
    rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hk
    by_cases he : Finsupp.single k 1 = ν
    · subst he; simp
    · simp [he] at hk
  have hmul : ∀ {P Q : MvPolynomial (Fin m) ℚ} {a b : ℕ},
      (∀ ν ∈ P.support, (∑ k : Fin m, ν k) = a) →
      (∀ ν ∈ Q.support, (∑ k : Fin m, ν k) = b) →
      ∀ ν ∈ (P * Q).support, (∑ k : Fin m, ν k) = a + b := by
    intro P Q a b hP hQ ν hν
    rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hν) with ⟨ν₁, h₁, ν₂, h₂, rfl⟩
    simp [Finset.sum_add_distrib, hP ν₁ h₁, hQ ν₂ h₂]
  have hpow : ∀ (t : Finset (Fin m)) (e : ℕ) (ν : Fin m →₀ ℕ),
      ν ∈ ((∑ k ∈ t, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ)) ^ e).support →
      (∑ k : Fin m, ν k) = e := by
    intro t e
    induction e with
    | zero =>
      intro ν hν
      rw [pow_zero, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hν
      by_cases h0 : 0 = ν
      · subst h0; simp
      · simp [h0] at hν
    | succ e ih =>
      intro ν hν
      rw [pow_succ] at hν
      exact hmul ih (h1 t) ν hν
  have hfin : ∀ (S : Finset (Fin M)) (ν : Fin m →₀ ℕ),
      ν ∈ (∏ r ∈ S,
        (∑ k ∈ s r, (MvPolynomial.X k : MvPolynomial (Fin m) ℚ)) ^ d r).support →
      (∑ k : Fin m, ν k) = ∑ r ∈ S, d r := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro ν hν
      rw [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hν
      by_cases h0 : 0 = ν
      · subst h0; simp
      · simp [h0] at hν
    | cons a S has ih =>
      intro ν hν
      rw [Finset.prod_cons] at hν
      rw [Finset.sum_cons]
      exact hmul (hpow (s a) (d a)) ih ν hν
  exact hfin Finset.univ

private theorem coeff_positiveRootProd_eq_reduced {n : ℕ} (hn : 1 ≤ n) :
    MvPolynomial.coeff
      (Finsupp.equivFunOnFinite.symm fun _ : Fin (2 * n - 1) => n)
      (positiveRootProd (2 * n - 1)) = (reducedWronskianConst n : ℤ) := by
  let m := 2 * n - 1
  let P : Finset (Fin (2 * n) × Fin (2 * n)) :=
    Finset.univ.filter fun p => p.1.1 < p.2.1
  let Iset : Fin (2 * n) × Fin (2 * n) → Finset (Fin m) :=
    fun p => Finset.univ.filter fun k => p.1.1 ≤ k.1 ∧ k.1 < p.2.1
  have hprod : positiveRootProd m =
      ∏ p ∈ P, ∑ k ∈ Iset p, (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) := by
    rw [positiveRootProd, ← Fintype.prod_prod_type', ← Finset.prod_filter]
    refine Finset.prod_bij (fun q hq =>
      (⟨q.1.1, by omega⟩, ⟨q.2.1 + 1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro q hq
      have hle : q.1.1 ≤ q.2.1 := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
    · intro q₁ _ q₂ _ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext (by omega))
    · intro p hp
      have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
      refine ⟨(⟨p.1.1, by omega⟩, ⟨p.2.1 - 1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, ?_⟩
      exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
    · intro q _
      simp only [Iset, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : (q.1.1 ≤ k.1 ∧ k.1 ≤ q.2.1) ↔ (q.1.1 ≤ k.1 ∧ k.1 < q.2.1 + 1) := by omega
      by_cases h : q.1.1 ≤ k.1 ∧ k.1 ≤ q.2.1
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [hprod, Finset.prod_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ (f : ∀ a ∈ P, Fin m),
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin m => n)
        (∏ a ∈ P.attach, (MvPolynomial.X (f a.1 a.2) : MvPolynomial (Fin m) ℤ)) =
      if ∀ k : Fin m, (P.attach.filter fun a => f a.1 a.2 = k).card = n then 1 else 0 := by
    intro f
    have hmon : ∏ a ∈ P.attach, (MvPolynomial.X (f a.1 a.2) : MvPolynomial (Fin m) ℤ) =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun k : Fin m =>
            (P.attach.filter fun a => f a.1 a.2 = k).card) 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      change _ = ∏ k : Fin m, (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^
        (P.attach.filter fun a => f a.1 a.2 = k).card
      symm
      calc ∏ k : Fin m, (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^
            (P.attach.filter fun a => f a.1 a.2 = k).card
          = ∏ k : Fin m, ∏ a ∈ P.attach.filter (fun a => f a.1 a.2 = k),
              (MvPolynomial.X (f a.1 a.2) : MvPolynomial (Fin m) ℤ) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            calc (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^
                  (P.attach.filter fun a => f a.1 a.2 = k).card
                = ∏ _a ∈ P.attach.filter (fun a => f a.1 a.2 = k), MvPolynomial.X k :=
                  (Finset.prod_const _).symm
              _ = _ := Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
        _ = ∏ a ∈ P.attach, MvPolynomial.X (f a.1 a.2) :=
            Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases hall : ∀ k : Fin m, (P.attach.filter fun a => f a.1 a.2 = k).card = n
    · have heq : (Finsupp.equivFunOnFinite.symm fun k : Fin m =>
          (P.attach.filter fun a => f a.1 a.2 = k).card) =
          Finsupp.equivFunOnFinite.symm (fun _ : Fin m => n) := by
        apply Finsupp.equivFunOnFinite.injective; ext k; exact hall k
      rw [if_pos heq, if_pos hall]
    · have hne : (Finsupp.equivFunOnFinite.symm fun k : Fin m =>
          (P.attach.filter fun a => f a.1 a.2 = k).card) ≠
          Finsupp.equivFunOnFinite.symm (fun _ : Fin m => n) := by
        intro heq
        apply hall
        intro k
        exact congrFun (congrArg Finsupp.equivFunOnFinite heq) k
      rw [if_neg hne, if_neg hall]
  rw [Finset.sum_congr rfl fun f _ => hterm f, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, reducedWronskianConst]
  congr 1
  have hm0 : 0 < m := by omega
  refine Finset.card_bij (fun f _ p => if hp : p ∈ P then f p hp else ⟨0, hm0⟩) ?_ ?_ ?_
  · intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfpi, hfcard⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun p => ⟨fun hlt => ?_, fun hnlt => ?_⟩,
      fun k => ?_⟩⟩
    · have hp : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt⟩
      simpa [dif_pos hp, Iset] using Finset.mem_pi.mp hfpi p hp
    · have hp : p ∉ P := fun h => hnlt (Finset.mem_filter.mp h).2
      simp [dif_neg hp]
    · refine Eq.trans ?_ (hfcard k)
      refine Finset.card_bij (fun p hp =>
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩⟩)
        ?_ ?_ ?_
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, hck⟩
        have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt⟩
        simp only [dif_pos hpP] at hck
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach P _, hck⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro a ha
        have hck := (Finset.mem_filter.mp ha).2
        exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ a.1,
          (Finset.mem_filter.mp a.2).2, by simpa [dif_pos a.2] using hck⟩, Subtype.ext rfl⟩
  · intro f₁ _ f₂ _ heq
    funext p hp
    have h := congrFun heq p
    simpa [dif_pos hp] using h
  · intro c hc
    rcases (Finset.mem_filter.mp hc).2 with ⟨hdom, hcard⟩
    refine ⟨fun p _ => c p, Finset.mem_filter.mpr ⟨Finset.mem_pi.mpr fun p hp => ?_,
      fun k => ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdom p).1 (Finset.mem_filter.mp hp).2⟩
    · refine Eq.trans ?_ (hcard k)
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a.1,
          (Finset.mem_filter.mp a.2).2, (Finset.mem_filter.mp ha).2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, hck⟩
        exact ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach P _, hck⟩, rfl⟩
    · ext p
      by_cases hp : p ∈ P
      · simp [dif_pos hp]
      · have hnlt : ¬ p.1.1 < p.2.1 := fun h =>
          hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
        simp [dif_neg hp, (hdom p).2 hnlt]

private theorem reducedWronskianConst_pos_aux {n : ℕ} (hn : 1 ≤ n) :
    0 < reducedWronskianConst n := by
  have hm : 0 < 2 * n - 1 := by omega
  let w : Fin (2 * n) × Fin (2 * n) → Fin (2 * n - 1) := fun p =>
    if hlt : p.1.1 < p.2.1 then
      if p.2.1 - p.1.1 ≤ n then ⟨p.1.1, by omega⟩ else ⟨p.2.1 - 1, by omega⟩
    else ⟨0, hm⟩
  refine Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨?_, ?_⟩⟩⟩
  · intro p
    refine ⟨fun hlt => ?_, fun hnlt => by dsimp only [w]; rw [dif_neg hnlt]⟩
    simp only [w, dif_pos hlt]
    by_cases hle : p.2.1 - p.1.1 ≤ n
    · rw [if_pos hle]; dsimp only; have := p.2.2; omega
    · rw [if_neg hle]; dsimp only; have := p.2.2; omega
  · intro k
    have hset : (Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        p.1.1 < p.2.1 ∧ w p = k) =
        Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
          (p.1.1 = k.1 ∧ k.1 + 1 ≤ p.2.1 ∧ p.2.1 ≤ k.1 + n) ∨
          (p.2.1 = k.1 + 1 ∧ p.1.1 + n < k.1 + 1) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hw⟩
        simp only [w, dif_pos hlt] at hw
        by_cases hle : p.2.1 - p.1.1 ≤ n
        · rw [if_pos hle] at hw
          have h1 : p.1.1 = k.1 := congrArg Fin.val hw
          left; omega
        · rw [if_neg hle] at hw
          have h1 : p.2.1 - 1 = k.1 := congrArg Fin.val hw
          right; omega
      · intro hor
        rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · refine ⟨by omega, ?_⟩
          have hlt : p.1.1 < p.2.1 := by omega
          have hle : p.2.1 - p.1.1 ≤ n := by omega
          simp only [w, dif_pos hlt, if_pos hle]
          exact Fin.ext h1
        · refine ⟨by omega, ?_⟩
          have hlt : p.1.1 < p.2.1 := by omega
          have hnle : ¬ p.2.1 - p.1.1 ≤ n := by omega
          simp only [w, dif_pos hlt, if_neg hnle]
          exact Fin.ext (by dsimp only; omega)
    rw [hset]
    let A := Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
      p.1.1 = k.1 ∧ k.1 + 1 ≤ p.2.1 ∧ p.2.1 ≤ k.1 + n
    let B := Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
      p.2.1 = k.1 + 1 ∧ p.1.1 + n < k.1 + 1
    have hunion : (Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        (p.1.1 = k.1 ∧ k.1 + 1 ≤ p.2.1 ∧ p.2.1 ≤ k.1 + n) ∨
        (p.2.1 = k.1 + 1 ∧ p.1.1 + n < k.1 + 1)) = A ∪ B :=
      Finset.filter_or _ _ _
    have hdisj : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun p hpA hpB => ?_
      have hA := (Finset.mem_filter.mp hpA).2
      have hB := (Finset.mem_filter.mp hpB).2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hcardA : A.card = (Finset.Icc (k.1 + 1) (min (2 * n - 1) (k.1 + n))).card := by
      refine Finset.card_bij (fun p _ => p.2.1) ?_ ?_ ?_
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        have hp2 := p.2.2
        rw [Finset.mem_Icc]; omega
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (Finset.mem_filter.mp hp₁).2.1
        have h2 := (Finset.mem_filter.mp hp₂).2.1
        exact Prod.ext (Fin.ext (h1.trans h2.symm)) (Fin.ext h)
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hklt := k.2
        refine ⟨(⟨k.1, by omega⟩, ⟨j, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        dsimp only
        exact ⟨rfl, hj.1, by omega⟩
    have hcardB : B.card = (Finset.range (k.1 + 1 - n)).card := by
      refine Finset.card_bij (fun p _ => p.1.1) ?_ ?_ ?_
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_range]; omega
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (Finset.mem_filter.mp hp₁).2.1
        have h2 := (Finset.mem_filter.mp hp₂).2.1
        exact Prod.ext (Fin.ext h) (Fin.ext (h1.trans h2.symm))
      · intro i hi
        rw [Finset.mem_range] at hi
        have hklt := k.2
        refine ⟨(⟨i, by omega⟩, ⟨k.1 + 1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        dsimp only
        exact ⟨rfl, by omega⟩
    rw [hcardA, hcardB, Nat.card_Icc, Finset.card_range]
    have hklt : k.1 < 2 * n - 1 := k.2
    omega

private theorem int_wronskian_eq_factorial_pow_mul_reduced {n : ℕ} (hn : 1 ≤ n) {a : ℤ}
    (ha : ∀ (w : Fin (2 * n) → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ i : Fin (2 * n), ContDiff ℝ (⊤ : ℕ∞) (w i)) →
      ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x : ℝ, alternatingDiffOp n w f x = (a : ℝ) * wronskian n w x * iteratedDeriv n f x) :
    a * (superfactorial (2 * n) : ℤ) =
      (n.factorial : ℤ) ^ (2 * n - 1) * (reducedWronskianConst n : ℤ) := by
  let m := 2 * n - 1
  let N := n * m
  let μ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)
  let U : Fin (2 * n) → MvPolynomial (Fin m) ℚ :=
    fun r => ∑ k : Fin m, if k.1 < r.1 then MvPolynomial.X k else 0
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (Fin m) ℚ) :=
    fun r j => ∑ d ∈ Finset.range (N + 1),
      MvPolynomial.C ((j.1 : ℚ) ^ d / (d.factorial : ℚ)) * U r ^ d
  have hsumμ : (∑ k : Fin m, μ k) = N := by
    simp [μ, N, mul_comm]
  have hway1 : MvPolynomial.coeff μ M.det =
      ((a : ℚ) * (superfactorial (2 * n) : ℚ)) / ((n.factorial : ℚ) ^ m) := by
    rw [← Matrix.det_transpose, Matrix.det_apply, MvPolynomial.coeff_sum]
    have hsum1 : ∑ σ : Equiv.Perm (Fin (2 * n)),
        MvPolynomial.coeff μ (Equiv.Perm.sign σ • ∏ r : Fin (2 * n), M.transpose (σ r) r) =
        (∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℚ) *
          ∏ k : Fin m,
            (∑ r : Fin (2 * n), if k.1 < r.1 then ((σ r).1 : ℚ) else 0) ^ n) /
          ((n.factorial : ℚ) ^ m) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← div_eq_mul_inv]
      have hsmul : Equiv.Perm.sign σ • ∏ r : Fin (2 * n), M.transpose (σ r) r =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ r : Fin (2 * n), M r (σ r) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simp [hs, Matrix.transpose_apply]
      rw [hsmul, MvPolynomial.coeff_C_mul,
        coeff_uniform_trunc_exp (fun r => ((σ r).1 : ℚ)), mul_div_assoc]
    rw [hsum1]
    congr 1
    have hexp := int_exp_vandermonde hn ha (fun j => (j.1 : ℝ))
    have hvand : ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, ((j.1 : ℝ) - (i.1 : ℝ)) =
        (superfactorial (2 * n) : ℝ) := by
      have hq := congrArg (fun q : ℚ => (q : ℝ)) (prod_vandermonde_nat (2 * n))
      simpa using hq
    rw [hvand] at hexp
    have hcast : ((∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        ∏ k : Fin m,
          (∑ r : Fin (2 * n), if k.1 < r.1 then ((σ r).1 : ℚ) else 0) ^ n : ℚ) : ℝ) =
        (((a : ℚ) * (superfactorial (2 * n) : ℚ) : ℚ) : ℝ) := by
      push_cast
      rw [← hexp]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      refine Finset.prod_bij (fun k _ => k.1 + 1) ?_ ?_ ?_ ?_
      · intro k _; have hk := k.2; rw [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; exact Fin.ext (by omega)
      · intro l hl
        rw [Finset.mem_Icc] at hl
        exact ⟨⟨l - 1, by dsimp only [m]; omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro k _
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hkr : k.1 < r.1
        · rw [if_pos hkr, if_pos (by omega : k.1 + 1 ≤ r.1)]; simp
        · rw [if_neg hkr, if_neg (by omega : ¬ k.1 + 1 ≤ r.1)]; simp
    exact Rat.cast_injective hcast
  have hway2 : MvPolynomial.coeff μ M.det = (reducedWronskianConst n : ℚ) := by
    have hdet_exp : M.det =
        ∑ d : Fin (2 * n) → Fin (N + 1),
          MvPolynomial.C (Matrix.det (fun r j : Fin (2 * n) => ((j.1 : ℚ) ^ (d r).1)) /
            ∏ r : Fin (2 * n), ((d r).1.factorial : ℚ)) *
          ∏ r : Fin (2 * n), U r ^ (d r).1 := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      have hrow_exp : ∀ σ : Equiv.Perm (Fin (2 * n)),
          Equiv.Perm.sign σ • ∏ r : Fin (2 * n), M.transpose (σ r) r =
          ∑ d : Fin (2 * n) → Fin (N + 1),
            MvPolynomial.C ((((Equiv.Perm.sign σ : ℤ) : ℚ) *
              ∏ r : Fin (2 * n), (((σ r).1 : ℚ) ^ (d r).1)) /
              ∏ r : Fin (2 * n), ((d r).1.factorial : ℚ)) *
            ∏ r : Fin (2 * n), U r ^ (d r).1 := by
        intro σ
        have hsmul : Equiv.Perm.sign σ • ∏ r : Fin (2 * n), M.transpose (σ r) r =
            MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) *
              ∏ r : Fin (2 * n), ∑ d : Fin (N + 1),
                MvPolynomial.C ((((σ r).1 : ℚ) ^ d.1) / (d.1.factorial : ℚ)) * U r ^ d.1 := by
          have hrw : (∏ r : Fin (2 * n), M.transpose (σ r) r) =
              ∏ r : Fin (2 * n), ∑ d : Fin (N + 1),
                MvPolynomial.C ((((σ r).1 : ℚ) ^ d.1) / (d.1.factorial : ℚ)) * U r ^ d.1 :=
            Finset.prod_congr rfl fun r _ => (Fin.sum_univ_eq_sum_range
              (fun d => MvPolynomial.C ((((σ r).1 : ℚ) ^ d) / (d.factorial : ℚ)) * U r ^ d)
              (N + 1)).symm
          rw [hrw]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
        rw [hsmul, Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.prod_mul_distrib, ← mul_assoc, ← map_prod, ← map_mul, Finset.prod_div_distrib,
          mul_div_assoc]
      simp_rw [hrow_exp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← map_sum, ← Finset.sum_mul]
      congr 3
      let D : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ :=
        fun r j => (j.1 : ℚ) ^ (d r).1
      change _ = D.det
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [hs, D, Matrix.transpose]
    rw [hdet_exp, MvPolynomial.coeff_sum]
    have hrange : ∑ k ∈ Finset.range (2 * n), k = N := by
      have h2 := sum_range_eq (2 * n)
      have h3 : 2 * N = 2 * n * (2 * n - 1) := by dsimp only [N, m]; ring
      omega
    have hfilter : ∀ d : Fin (2 * n) → Fin (N + 1),
        MvPolynomial.coeff μ
          (MvPolynomial.C (Matrix.det (fun r j : Fin (2 * n) => ((j.1 : ℚ) ^ (d r).1)) /
            ∏ r : Fin (2 * n), ((d r).1.factorial : ℚ)) *
          ∏ r : Fin (2 * n), U r ^ (d r).1) =
        if Function.Injective (fun r => (d r).1) ∧ ∑ r : Fin (2 * n), (d r).1 = N then
          MvPolynomial.coeff μ
            (MvPolynomial.C (Matrix.det (fun r j : Fin (2 * n) => ((j.1 : ℚ) ^ (d r).1)) /
              ∏ r : Fin (2 * n), ((d r).1.factorial : ℚ)) *
              ∏ r : Fin (2 * n), U r ^ (d r).1)
        else 0 := by
      intro d
      by_cases h : Function.Injective (fun r => (d r).1) ∧ ∑ r : Fin (2 * n), (d r).1 = N
      · rw [if_pos h]
      · rw [if_neg h, MvPolynomial.coeff_C_mul]
        by_cases hinj : Function.Injective (fun r => (d r).1)
        · have hne : ∑ r : Fin (2 * n), (d r).1 ≠ N := fun hs => h ⟨hinj, hs⟩
          have hsupp : ∀ ν ∈ (∏ r : Fin (2 * n), U r ^ (d r).1).support,
              (∑ k : Fin m, ν k) = ∑ r : Fin (2 * n), (d r).1 := by
            have hUeq : ∀ r, U r = ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < r.1),
                (MvPolynomial.X k : MvPolynomial (Fin m) ℚ) := by
              intro r; simp [U, Finset.sum_filter]
            simp_rw [hUeq]
            exact support_prod_linear_pow _ (fun r => (d r).1)
          rw [coeff_eq_zero_of_homog_ne hsupp (by rw [hsumμ]; exact hne.symm), mul_zero]
        · have hpair : ∃ r₁ r₂ : Fin (2 * n), r₁ ≠ r₂ ∧ (d r₁).1 = (d r₂).1 := by
            by_contra hall
            apply hinj
            intro r₁ r₂ hr
            by_contra hne
            exact hall ⟨r₁, r₂, hne, hr⟩
          rcases hpair with ⟨r₁, r₂, hrne, hreq⟩
          have hdet0 : Matrix.det (fun r j : Fin (2 * n) => ((j.1 : ℚ) ^ (d r).1)) = 0 :=
            Matrix.det_zero_of_row_eq hrne (by ext j; rw [hreq])
          rw [hdet0, zero_div, zero_mul]
    rw [Finset.sum_congr rfl fun d _ => hfilter d, ← Finset.sum_filter]
    have h2nle : 2 * n ≤ N + 1 := by
      have hm1 : 1 ≤ m := by omega
      have : 2 * n ≤ n * m + 1 := by
        cases n with
        | zero => omega
        | succ n' =>
          have hmeq : m = 2 * n' + 1 := by dsimp only [m]; omega
          rw [hmeq]
          nlinarith
      exact this
    have hbij :
        (∑ d ∈ Finset.univ.filter (fun d : Fin (2 * n) → Fin (N + 1) =>
            Function.Injective (fun r => (d r).1) ∧ ∑ r : Fin (2 * n), (d r).1 = N),
          MvPolynomial.coeff μ
            (MvPolynomial.C (Matrix.det (fun r j : Fin (2 * n) => ((j.1 : ℚ) ^ (d r).1)) /
              ∏ r : Fin (2 * n), ((d r).1.factorial : ℚ)) *
            ∏ r : Fin (2 * n), U r ^ (d r).1)) =
        ∑ π : Equiv.Perm (Fin (2 * n)),
          ((Equiv.Perm.sign π : ℤ) : ℚ) *
            MvPolynomial.coeff μ (∏ r : Fin (2 * n), U r ^ (π r).1) := by
      symm
      refine Finset.sum_bij (fun π _ r => ⟨(π r).1, by have := (π r).2; omega⟩) ?_ ?_ ?_ ?_
      · intro π _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro r₁ r₂ h; exact π.injective (Fin.ext h)
        · simp only
          exact (Equiv.sum_comp π (fun i : Fin (2 * n) => i.1)).trans
            ((Fin.sum_univ_eq_sum_range (fun k : ℕ => k) (2 * n)).trans hrange)
      · intro π₁ _ π₂ _ h
        ext r; simpa using congrArg (fun x : Fin (N + 1) => x.1) (congrFun h r)
      · intro d hd
        rcases (Finset.mem_filter.mp hd).2 with ⟨hinj, hsd⟩
        have hlt := (inj_sum_ge_and_eq_iff hinj).2 (by rw [hrange]; exact hsd)
        let g : Fin (2 * n) → Fin (2 * n) := fun r => ⟨(d r).1, hlt r⟩
        have hginj : Function.Injective g := fun r₁ r₂ h =>
          hinj (by simpa [g] using congrArg (fun x : Fin (2 * n) => x.1) h)
        let π : Equiv.Perm (Fin (2 * n)) :=
          Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hginj)
        refine ⟨π, Finset.mem_univ π, ?_⟩
        ext r; rfl
      · intro π _
        rw [MvPolynomial.coeff_C_mul]
        congr 1
        have hfac_prod : ∏ r : Fin (2 * n), ((π r).1.factorial : ℚ) =
            (superfactorial (2 * n) : ℚ) := by
          exact (Equiv.prod_comp π (fun i : Fin (2 * n) => (i.1.factorial : ℚ))).trans
            ((Fin.prod_univ_eq_prod_range (fun k : ℕ => (k.factorial : ℚ)) (2 * n)).trans
              (by rw [superfactorial, Nat.cast_prod]))
        have hdet_pi : Matrix.det (fun r j : Fin (2 * n) => ((j.1 : ℚ) ^ (π r).1)) =
            ((Equiv.Perm.sign π : ℤ) : ℚ) * (superfactorial (2 * n) : ℚ) := by
          have hp := Matrix.det_permute π
            (fun r j : Fin (2 * n) => ((j.1 : ℚ) ^ r.1))
          have hv : Matrix.det (fun r j : Fin (2 * n) => ((j.1 : ℚ) ^ r.1)) =
              (superfactorial (2 * n) : ℚ) := by
            have htr : (fun r j : Fin (2 * n) => ((j.1 : ℚ) ^ r.1)) =
                (Matrix.vandermonde (fun j : Fin (2 * n) => (j.1 : ℚ))).transpose := by
              ext r j; rfl
            rw [htr, Matrix.det_transpose, Matrix.det_vandermonde, prod_vandermonde_nat]
          have hsub : (Matrix.submatrix (fun r j : Fin (2 * n) => ((j.1 : ℚ) ^ r.1)) π id) =
              (fun r j : Fin (2 * n) => ((j.1 : ℚ) ^ (π r).1)) := by ext r j; rfl
          rw [hsub, hv] at hp
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simpa [hs] using hp
        have hsf_ne : (superfactorial (2 * n) : ℚ) ≠ 0 := by
          refine Nat.cast_ne_zero.mpr ?_
          rw [superfactorial]
          exact Finset.prod_ne_zero_iff.mpr fun k _ => Nat.factorial_ne_zero k
        simp only
        rw [hdet_pi, hfac_prod, mul_div_cancel_right₀ _ hsf_ne]
    rw [hbij]
    have hvU : ∑ π : Equiv.Perm (Fin (2 * n)),
        ((Equiv.Perm.sign π : ℤ) : ℚ) *
          MvPolynomial.coeff μ (∏ r : Fin (2 * n), U r ^ (π r).1) =
        MvPolynomial.coeff μ (Matrix.vandermonde U).det := by
      rw [← Matrix.det_transpose, Matrix.det_apply, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;>
        simp [hs, Matrix.vandermonde, Matrix.transpose]
    rw [hvU, Matrix.det_vandermonde]
    have hmap : ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, (U j - U i) =
        MvPolynomial.map (Int.castRingHom ℚ) (positiveRootProd m) := by
      have hlhs_p : ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, (U j - U i) =
          ∏ p ∈ (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))).filter
            (fun p => p.1.1 < p.2.1), (U p.2 - U p.1) := by
        rw [Finset.prod_filter, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_filter]
        exact Finset.prod_congr
          (by ext j; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ,
            true_and]; rfl)
          fun _ _ => rfl
      have hrhs_p : MvPolynomial.map (Int.castRingHom ℚ) (positiveRootProd m) =
          ∏ q ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.1.1 ≤ q.2.1),
            ∑ k : Fin m, if q.1.1 ≤ k.1 ∧ k.1 ≤ q.2.1 then
              (MvPolynomial.X k : MvPolynomial (Fin m) ℚ) else 0 := by
        rw [positiveRootProd, ← Fintype.prod_prod_type', map_prod, Finset.prod_filter]
        refine Finset.prod_congr rfl fun q _ => ?_
        by_cases hle : q.1.1 ≤ q.2.1
        · rw [if_pos hle, if_pos hle, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : q.1.1 ≤ k.1 ∧ k.1 ≤ q.2.1
          · rw [if_pos hk, if_pos hk, MvPolynomial.map_X]
          · rw [if_neg hk, if_neg hk, map_zero]
        · rw [if_neg hle, if_neg hle, map_one]
      rw [hlhs_p, hrhs_p]
      refine Finset.prod_bij (fun p hp =>
        (⟨p.1.1, by have := (Finset.mem_filter.mp hp).2; have := p.2.2; omega⟩,
         ⟨p.2.1 - 1, by have := p.2.2; omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.1.1 < p₁.2.1 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1.1 < p₂.2.1 := (Finset.mem_filter.mp hp₂).2
        have hf1 : p₁.1.1 = p₂.1.1 := congrArg (fun x : Fin m => x.1) (congrArg Prod.fst h)
        have hf2 : p₁.2.1 - 1 = p₂.2.1 - 1 :=
          congrArg (fun x : Fin m => x.1) (congrArg Prod.snd h)
        exact Prod.ext (Fin.ext hf1) (Fin.ext (by omega))
      · intro q hq
        have hle : q.1.1 ≤ q.2.1 := (Finset.mem_filter.mp hq).2
        have h1 := q.1.2; have h2 := q.2.2
        refine ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1 + 1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
        exact Prod.ext (Fin.ext rfl) (Fin.ext (Nat.add_sub_cancel _ 1))
      · intro p hp
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
        dsimp only
        simp only [U, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : k.1 < p.1.1
        · have h2 : k.1 < p.2.1 := by omega
          have h3 : ¬ (p.1.1 ≤ k.1 ∧ k.1 ≤ p.2.1 - 1) := by omega
          rw [if_pos h2, if_pos h1, if_neg h3, sub_self]
        · by_cases h2 : k.1 < p.2.1
          · have h3 : p.1.1 ≤ k.1 ∧ k.1 ≤ p.2.1 - 1 := by omega
            rw [if_pos h2, if_neg h1, if_pos h3, sub_zero]
          · have h3 : ¬ (p.1.1 ≤ k.1 ∧ k.1 ≤ p.2.1 - 1) := by omega
            rw [if_neg h2, if_neg h1, if_neg h3, sub_self]
    rw [hmap, MvPolynomial.coeff_map, coeff_positiveRootProd_eq_reduced hn]
    simp
  have heq : ((a : ℚ) * (superfactorial (2 * n) : ℚ)) / ((n.factorial : ℚ) ^ m) =
      (reducedWronskianConst n : ℚ) := hway1.symm.trans hway2
  have hfnz : ((n.factorial : ℚ) ^ m) ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hmul : (a : ℚ) * (superfactorial (2 * n) : ℚ) =
      ((n.factorial : ℚ) ^ m) * (reducedWronskianConst n : ℚ) := by
    rw [div_eq_iff hfnz] at heq
    linarith
  exact Int.cast_injective (α := ℚ) (by push_cast; exact hmul)

/-- For every `n ≥ 1`, `reducedWronskianConst n` is strictly positive and equals the uniform
degree-`n` coefficient `[X_0^n ⋯ X_{2n-2}^n]` of `positiveRootProd (2n - 1)`. -/
theorem reducedWronskianConst_pos_and_coeff {n : ℕ} (hn : 1 ≤ n) :
    0 < reducedWronskianConst n ∧
      MvPolynomial.coeff
        (Finsupp.equivFunOnFinite.symm fun _ : Fin (2 * n - 1) => n)
        (positiveRootProd (2 * n - 1)) = (reducedWronskianConst n : ℤ) :=
  ⟨reducedWronskianConst_pos_aux hn, coeff_positiveRootProd_eq_reduced hn⟩

/-- Alternating differential-operator Wronskian identity for OEIS A392714: for every `n ≥ 1`, all
smooth weight functions `w_0, ..., w_{2n-1}` on `ℝ`, every smooth `f : ℝ → ℝ`, and every `x : ℝ`,
`alternatingDiffOp n w f x = oeisA392714 n * wronskian n w x * iteratedDeriv n f x`. -/
theorem alternatingDiffOp_eq_wronskian {n : ℕ} (hn : 1 ≤ n)
    (w : Fin (2 * n) → ℝ → ℝ) (f : ℝ → ℝ)
    (hw : ∀ i : Fin (2 * n), ContDiff ℝ (⊤ : ℕ∞) (w i))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    alternatingDiffOp n w f x =
      (oeisA392714 n : ℝ) * wronskian n w x * iteratedDeriv n f x := by
  rcases exists_int_wronskian_identity hn with ⟨a, ha⟩
  have hraw := int_wronskian_mul_superfactorial hn ha
  have hred := int_wronskian_eq_factorial_pow_mul_reduced hn ha
  have hsf_pos : 0 < superfactorial (2 * n) :=
    Finset.prod_pos fun k _ => Nat.factorial_pos k
  have hrhs_pos : 0 < (n.factorial : ℤ) ^ (2 * n - 1) * (reducedWronskianConst n : ℤ) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) _)
      (Nat.cast_pos.mpr (reducedWronskianConst_pos_aux hn))
  have ha_pos : 0 < a :=
    pos_of_mul_pos_left (hred.symm ▸ hrhs_pos) (Nat.cast_nonneg _)
  have ha_eq : (oeisA392714 n : ℤ) = a := by
    rw [oeisA392714, ← hraw]
    have hnat : a.toNat = a.natAbs := by omega
    have h1 : (a * (superfactorial (2 * n) : ℤ)).toNat = a.toNat * superfactorial (2 * n) := by
      have : a = (a.toNat : ℤ) := (Int.toNat_of_nonneg ha_pos.le).symm
      conv_lhs => rw [this, ← Nat.cast_mul, Int.toNat_natCast]
    rw [h1, Nat.mul_div_cancel _ hsf_pos, Int.toNat_of_nonneg ha_pos.le]
  rw [← Int.cast_natCast, ha_eq]
  exact ha w f hw hf x

/-- Late-growing permutation formula for OEIS A392714 (Shah and Kiselev, Claim 4.1):
`oeisA392714 n * superfactorial (2n) = lateGrowingRawSum n` for all `n ≥ 1`. -/
theorem oeisA392714_mul_superfactorial_eq_lateGrowingRawSum {n : ℕ} (hn : 1 ≤ n) :
    (oeisA392714 n : ℤ) * (superfactorial (2 * n) : ℤ) = lateGrowingRawSum n :=
  int_wronskian_mul_superfactorial hn
    (fun w f hw hf x => by simpa using alternatingDiffOp_eq_wronskian hn w f hw hf x)

/-- Positive-root factorization for OEIS A392714: for every `n ≥ 1`,
`oeisA392714 n * superfactorial (2n) = (n!)^{2n-1} * reducedWronskianConst n`. -/
theorem oeisA392714_mul_superfactorial_eq_factorial_pow_mul_reduced {n : ℕ} (hn : 1 ≤ n) :
    oeisA392714 n * superfactorial (2 * n) =
      n.factorial ^ (2 * n - 1) * reducedWronskianConst n := by
  have hz := int_wronskian_eq_factorial_pow_mul_reduced hn
    (a := (oeisA392714 n : ℤ))
    (fun w f hw hf x => by simpa using alternatingDiffOp_eq_wronskian hn w f hw hf x)
  exact_mod_cast hz

/-- Strict positivity of every term of OEIS A392714: `0 < oeisA392714 n` for all `n ≥ 1`. -/
theorem oeisA392714_pos {n : ℕ} (hn : 1 ≤ n) : 0 < oeisA392714 n := by
  have hprod : 0 < oeisA392714 n * superfactorial (2 * n) := by
    rw [oeisA392714_mul_superfactorial_eq_factorial_pow_mul_reduced hn]
    exact Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos n)) (reducedWronskianConst_pos_aux hn)
  exact Nat.pos_of_mul_pos_right hprod

/-- Characterization of the defining predicate `IsWronskianConst`: for every `n ≥ 1`, a natural
number `m` satisfies `IsWronskianConst n m` if and only if `m = oeisA392714 n`. -/
theorem isWronskianConst_iff {n m : ℕ} (hn : 1 ≤ n) :
    IsWronskianConst n m ↔ m = oeisA392714 n := by
  constructor
  · rintro ⟨_, hm⟩
    have h1 := int_wronskian_mul_superfactorial hn (a := (m : ℤ))
      (fun w f hw hf x => by simpa using hm w f hw hf x)
    have h2 := oeisA392714_mul_superfactorial_eq_lateGrowingRawSum hn
    have hsf : (superfactorial (2 * n) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => Nat.factorial_ne_zero k)
    have hz : (m : ℤ) = (oeisA392714 n : ℤ) := mul_right_cancel₀ hsf (h1.trans h2.symm)
    exact Int.ofNat.inj hz
  · rintro rfl
    exact ⟨oeisA392714_pos hn, alternatingDiffOp_eq_wronskian hn⟩

/-- Existence and uniqueness of the positive integer Wronskian constant `a(n)` for every `n ≥ 1`. -/
theorem existsUnique_isWronskianConst {n : ℕ} (hn : 1 ≤ n) :
    ∃! m : ℕ, IsWronskianConst n m :=
  ⟨oeisA392714 n, (isWronskianConst_iff hn).mpr rfl, fun _ hm => (isWronskianConst_iff hn).mp hm⟩

/-- Exponential-weight Vandermonde identity (Dzhumadil'daev, 2014): for every `n ≥ 1` and
`v : Fin (2n) → ℝ`, the alternating product of `n`-th powers of suffix sums equals `oeisA392714 n`
times the Vandermonde product of `v`. -/
theorem exponential_vandermonde_identity {n : ℕ} (hn : 1 ≤ n) (v : Fin (2 * n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (2 * n)), (Equiv.Perm.sign σ : ℤ) *
      ∏ k ∈ Finset.Icc 1 (2 * n - 1),
        (∑ j : Fin (2 * n), if k ≤ j.1 then v (σ j) else 0) ^ n =
    (oeisA392714 n : ℝ) * ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, (v j - v i) :=
  int_exp_vandermonde hn
    (fun w f hw hf x => by simpa using alternatingDiffOp_eq_wronskian hn w f hw hf x) v

/-- General prime-power divisibility bound for all `n ≥ 1` and all primes `q`, deduced from the
integrality of `reducedWronskianConst n`. -/
theorem factorial_pow_le_padicValNat_mul_superfactorial {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) :
    (2 * n - 1) * padicValNat q n.factorial ≤
      padicValNat q (oeisA392714 n) + padicValNat q (superfactorial (2 * n)) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have han : oeisA392714 n ≠ 0 := (oeisA392714_pos hn).ne'
  have hsf : superfactorial (2 * n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.factorial_ne_zero k
  have hfn : n.factorial ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero n)
  have hdn : reducedWronskianConst n ≠ 0 := (reducedWronskianConst_pos_aux hn).ne'
  rw [← padicValNat.mul han hsf,
    oeisA392714_mul_superfactorial_eq_factorial_pow_mul_reduced hn,
    padicValNat.mul hfn hdn, padicValNat.pow]
  exact Nat.le_add_right _ _

/-- Exact initial values `a(1) = 1` and `a(2) = 2` (together with `D(1) = 1` and `D(2) = 3`). -/
theorem oeisA392714_one_and_two :
    oeisA392714 1 = 1 ∧ oeisA392714 2 = 2 ∧
      reducedWronskianConst 1 = 1 ∧ reducedWronskianConst 2 = 3 := by
  have hd1 : reducedWronskianConst 1 = 1 := by
    have hc := (coeff_positiveRootProd_eq_reduced (n := 1) le_rfl).symm
    have hp : positiveRootProd 1 = MvPolynomial.X 0 := by
      simp [positiveRootProd]
    have hμ : (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 => (1 : ℕ)) = Finsupp.single 0 1 := by
      apply Finsupp.ext; intro i; fin_cases i; simp
    rw [hp, hμ, MvPolynomial.X, MvPolynomial.coeff_monomial, if_pos rfl] at hc
    exact Int.ofNat.inj hc
  have ha1 : oeisA392714 1 = 1 := by
    have h := oeisA392714_mul_superfactorial_eq_factorial_pow_mul_reduced (n := 1) le_rfl
    have hsf : superfactorial 2 = 1 := by
      simp [superfactorial, Finset.prod_range_succ]
    rw [hsf, hd1] at h
    simpa using h
  have hd2 : reducedWronskianConst 2 = 3 := by
    have hc := (coeff_positiveRootProd_eq_reduced (n := 2) (by omega)).symm
    let x0 : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
    let x2 : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
    have hp : positiveRootProd 3 =
        x0 * x1 * x2 * (x0 + x1) * (x1 + x2) * (x0 + x1 + x2) := by
      simp only [positiveRootProd, Fin.prod_univ_three, Fin.sum_univ_three,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, x0, x1, x2]
      norm_num
      ring
    have hexp : x0 * x1 * x2 * (x0 + x1) * (x1 + x2) * (x0 + x1 + x2) =
        MvPolynomial.C 3 * (x0 ^ 2 * x1 ^ 2 * x2 ^ 2) +
        (x0 ^ 3 * x1 ^ 2 * x2 + x0 ^ 3 * x1 * x2 ^ 2 +
         MvPolynomial.C 2 * (x0 ^ 2 * x1 ^ 3 * x2) +
         MvPolynomial.C 2 * (x0 * x1 ^ 3 * x2 ^ 2) +
         x0 ^ 2 * x1 * x2 ^ 3 + x0 * x1 ^ 2 * x2 ^ 3 +
         x0 * x1 ^ 4 * x2) := by
      simp only [map_ofNat]
      ring
    let μ2 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2
    have hmon : ∀ a b c : ℕ,
        MvPolynomial.coeff μ2 (x0 ^ a * x1 ^ b * x2 ^ c) =
          if a = 2 ∧ b = 2 ∧ c = 2 then 1 else 0 := by
      intro a b c
      let ν : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c]
      have hm : x0 ^ a * x1 ^ b * x2 ^ c = MvPolynomial.monomial ν 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
          Fin.prod_univ_three]
        simp [ν, x0, x1, x2]
      rw [hm, MvPolynomial.coeff_monomial]
      have hiff : ν = μ2 ↔ a = 2 ∧ b = 2 ∧ c = 2 := by
        constructor
        · intro h
          have hf := congrArg Finsupp.equivFunOnFinite h
          exact ⟨by simpa [ν, μ2] using congrFun hf 0,
            by simpa [ν, μ2] using congrFun hf 1,
            by simpa [ν, μ2] using congrFun hf 2⟩
        · rintro ⟨rfl, rfl, rfl⟩
          apply Finsupp.equivFunOnFinite.injective
          ext i; fin_cases i <;> rfl
      by_cases habc : a = 2 ∧ b = 2 ∧ c = 2
      · rw [if_pos (hiff.mpr habc), if_pos habc]
      · rw [if_neg (fun h => habc (hiff.mp h)), if_neg habc]
    change (reducedWronskianConst 2 : ℤ) = MvPolynomial.coeff μ2 (positiveRootProd 3) at hc
    rw [hp, hexp] at hc
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul] at hc
    have h1 := hmon 2 2 2
    have h2 := hmon 3 2 1
    have h3 := hmon 3 1 2
    have h4 := hmon 2 3 1
    have h5 := hmon 1 3 2
    have h6 := hmon 2 1 3
    have h7 := hmon 1 2 3
    have h8 := hmon 1 4 1
    simp only [pow_one] at h2 h3 h4 h5 h6 h7 h8
    have hc3 : (reducedWronskianConst 2 : ℤ) = 3 := by
      rw [hc, h1, h2, h3, h4, h5, h6, h7, h8]; norm_num
    exact Int.ofNat.inj hc3
  have ha2 : oeisA392714 2 = 2 := by
    have h := oeisA392714_mul_superfactorial_eq_factorial_pow_mul_reduced (n := 2) (by omega)
    have hsf : superfactorial 4 = 12 := by
      rw [superfactorial]
      iterate 4 rw [Finset.prod_range_succ]
      rw [Finset.prod_range_zero,
        show Nat.factorial 0 = 1 from rfl, show Nat.factorial 1 = 1 from rfl,
        show Nat.factorial 2 = 2 from rfl, show Nat.factorial 3 = 6 from rfl]
      norm_num
    have hf2 : (2 : ℕ).factorial = 2 := rfl
    rw [hsf, hd2, hf2] at h
    omega
  exact ⟨ha1, ha2, hd1, hd2⟩

/-! ## Section 3: Master quotient-polynomial factorization over `S_{2n-1}` -/

private noncomputable def primRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

private noncomputable def rootsFinset (n : ℕ) : Finset ℂ :=
  (Finset.range n).image fun a => primRoot n ^ a

private theorem isPrimitiveRoot_primRoot {n : ℕ} (hn : 1 ≤ n) :
    IsPrimitiveRoot (primRoot n) n :=
  Complex.isPrimitiveRoot_exp n (by omega)

private theorem rootsFinset_card {n : ℕ} (hn : 1 ≤ n) :
    (rootsFinset n).card = n := by
  have hζ := isPrimitiveRoot_primRoot hn
  rw [rootsFinset, Finset.card_image_of_injOn hζ.injOn_pow, Finset.card_range]

private theorem mem_rootsFinset_iff {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    z ∈ rootsFinset n ↔ z ^ n = 1 := by
  have hζ := isPrimitiveRoot_primRoot hn
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · intro hz
    have hpoly_roots : ∀ w ∈ rootsFinset n,
        Polynomial.IsRoot (Polynomial.X ^ n - 1 : Polynomial ℂ) w := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    have hPne : (Polynomial.X ^ n - 1 : Polynomial ℂ) ≠ 0 := by
      simpa using Polynomial.X_pow_sub_C_ne_zero (R := ℂ) (by omega : 0 < n) 1
    have hsub : rootsFinset n ⊆ (Polynomial.X ^ n - 1 : Polynomial ℂ).roots.toFinset := by
      intro w hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hpoly_roots w hw
    have hle : (Polynomial.X ^ n - 1 : Polynomial ℂ).roots.toFinset.card ≤ n := by
      calc (Polynomial.X ^ n - 1 : Polynomial ℂ).roots.toFinset.card
          ≤ (Polynomial.X ^ n - 1 : Polynomial ℂ).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Polynomial.X ^ n - 1 : Polynomial ℂ).natDegree := Polynomial.card_roots' _
        _ = n := by simpa using (Polynomial.natDegree_X_pow_sub_C (n := n) (r := (1 : ℂ)))
    have heq : rootsFinset n = (Polynomial.X ^ n - 1 : Polynomial ℂ).roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by rw [rootsFinset_card hn]; exact hle)
    rw [heq, Multiset.mem_toFinset, Polynomial.mem_roots hPne]
    simp [hz]

private theorem mem_rootsFinset_ne_zero {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ rootsFinset n) : z ≠ 0 := by
  intro h0
  have h1 := (mem_rootsFinset_iff hn z).mp hz
  rw [h0, zero_pow (by omega)] at h1
  exact zero_ne_one h1

private theorem sum_rootsFinset_pow {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ∑ z ∈ rootsFinset n, z ^ d = if n ∣ d then (n : ℂ) else 0 := by
  have hζ := isPrimitiveRoot_primRoot hn
  have hinj : Set.InjOn (fun a : ℕ => primRoot n ^ a) (Finset.range n) := hζ.injOn_pow
  rw [rootsFinset, Finset.sum_image hinj]
  have hrw : ∀ a ∈ Finset.range n, (primRoot n ^ a) ^ d = (primRoot n ^ d) ^ a := by
    intro a _; rw [← pow_mul, mul_comm, pow_mul]
  rw [Finset.sum_congr rfl hrw]
  by_cases hd : n ∣ d
  · rw [if_pos hd]
    have h1 : primRoot n ^ d = 1 := (hζ.pow_eq_one_iff_dvd d).mpr hd
    simp [h1]
  · rw [if_neg hd]
    have hne : primRoot n ^ d ≠ 1 := fun h => hd ((hζ.pow_eq_one_iff_dvd d).mp h)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm d n, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

private theorem sum_rootsFinset_zpow {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    ∑ z ∈ rootsFinset n, z ^ d = if (n : ℤ) ∣ d then (n : ℂ) else 0 := by
  have hnpos : (0 : ℤ) < (n : ℤ) := by omega
  let r : ℕ := (d % (n : ℤ)).toNat
  have hr_eq : (r : ℤ) = d % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg d hnpos.ne')
  have hrw : ∀ z ∈ rootsFinset n, z ^ d = z ^ r := by
    intro z hz
    have hzn : z ^ n = 1 := (mem_rootsFinset_iff hn z).mp hz
    have hzne : z ≠ 0 := mem_rootsFinset_ne_zero hn hz
    have hdecomp : d = (n : ℤ) * (d / (n : ℤ)) + (r : ℤ) := by
      rw [hr_eq]; exact (Int.mul_ediv_add_emod d (n : ℤ)).symm
    rw [hdecomp, zpow_add₀ hzne, zpow_mul, zpow_natCast, hzn, one_zpow, one_mul, zpow_natCast]
  rw [Finset.sum_congr rfl hrw, sum_rootsFinset_pow hn r]
  have hdvd : (n ∣ r) ↔ ((n : ℤ) ∣ d) := by
    rw [← Int.natCast_dvd_natCast, hr_eq]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨d / (n : ℤ) + q, ?_⟩
      have h := (Int.mul_ediv_add_emod d (n : ℤ)).symm
      rw [hq] at h; linarith
    · rintro ⟨q, rfl⟩
      simp
  by_cases h : n ∣ r
  · rw [if_pos h, if_pos (hdvd.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hdvd.mpr h'))]

private theorem root_quotient_filter {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 0)
    (hne1 : ∀ z ∈ rootsFinset n, z * s ≠ 1) (M : ℕ) :
    ((n : ℂ)⁻¹) * ∑ z ∈ rootsFinset n,
      (z * s) ^ M * ((1 - (s ^ n)⁻¹) / (1 - (z * s)⁻¹)) = (s ^ n) ^ (M / n) := by
  have hgeom : ∀ z ∈ rootsFinset n,
      (1 - (s ^ n)⁻¹) / (1 - (z * s)⁻¹) = ∑ a ∈ Finset.range n, ((z * s)⁻¹) ^ a := by
    intro z hz
    have huz : z * s ≠ 0 := mul_ne_zero (mem_rootsFinset_ne_zero hn hz) hs
    have hinv_ne : (z * s)⁻¹ ≠ 1 := by
      intro h
      apply hne1 z hz
      exact inv_eq_one.mp h
    have hpow : ((z * s)⁻¹) ^ n = (s ^ n)⁻¹ := by
      rw [inv_pow, mul_pow, (mem_rootsFinset_iff hn z).mp hz, one_mul]
    rw [geom_sum_eq hinv_ne, hpow]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  have hterm : ∀ z ∈ rootsFinset n,
      (z * s) ^ M * ((1 - (s ^ n)⁻¹) / (1 - (z * s)⁻¹)) =
      (s ^ n) ^ (M / n) * ∑ a ∈ Finset.range n,
        s ^ (((M % n : ℕ) : ℤ) - (a : ℤ)) * z ^ (((M % n : ℕ) : ℤ) - (a : ℤ)) := by
    intro z hz
    rw [hgeom z hz]
    have hzn : z ^ n = 1 := (mem_rootsFinset_iff hn z).mp hz
    have hzne : z ≠ 0 := mem_rootsFinset_ne_zero hn hz
    have hM : (z * s) ^ M = (s ^ n) ^ (M / n) * (z * s) ^ (M % n) := by
      conv_lhs => rw [← Nat.div_add_mod M n]
      rw [pow_add, pow_mul, mul_pow, hzn, one_mul]
    rw [hM, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zpow_sub₀ hs, zpow_sub₀ hzne]
    simp only [zpow_natCast]
    rw [mul_pow, inv_pow, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∑ a ∈ Finset.range n,
      ∑ z ∈ rootsFinset n,
        s ^ (((M % n : ℕ) : ℤ) - (a : ℤ)) * z ^ (((M % n : ℕ) : ℤ) - (a : ℤ)) =
      (n : ℂ) := by
    have ha_eq : ∀ a ∈ Finset.range n,
        ∑ z ∈ rootsFinset n,
          s ^ (((M % n : ℕ) : ℤ) - (a : ℤ)) * z ^ (((M % n : ℕ) : ℤ) - (a : ℤ)) =
        if a = M % n then (n : ℂ) else 0 := by
      intro a ha
      rw [← Finset.mul_sum, sum_rootsFinset_zpow hn]
      have halt : a < n := Finset.mem_range.mp ha
      have hmlt : M % n < n := Nat.mod_lt M (by omega)
      by_cases ham : a = M % n
      · subst ham
        simp
      · have hndvd : ¬ ((n : ℤ) ∣ (((M % n : ℕ) : ℤ) - (a : ℤ))) := by
          rintro ⟨q, hq⟩
          have h1 : -((n : ℤ)) < (n : ℤ) * q := by omega
          have h2 : (n : ℤ) * q < (n : ℤ) := by omega
          have hq0 : q = 0 := by nlinarith
          rw [hq0, mul_zero] at hq
          omega
        rw [if_neg hndvd, if_neg ham, mul_zero]
    rw [Finset.sum_congr rfl ha_eq, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr (Nat.mod_lt M (by omega)))]
  rw [hinner]
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private theorem prod_one_sub_roots {n : ℕ} (hn : 1 ≤ n) :
    ∏ z ∈ (rootsFinset n).erase 1, (1 - z) = (n : ℂ) := by
  have h1mem : (1 : ℂ) ∈ rootsFinset n := (mem_rootsFinset_iff hn 1).mpr (one_pow n)
  let P : Polynomial ℂ := Polynomial.X ^ n - 1
  have hPne : P ≠ 0 := by
    simpa [P] using Polynomial.X_pow_sub_C_ne_zero (R := ℂ) (by omega : 0 < n) 1
  have hPmon : P.Monic := by
    simpa [P] using Polynomial.monic_X_pow_sub_C (1 : ℂ) (by omega : n ≠ 0)
  have hfac : P = ∏ z ∈ rootsFinset n, (Polynomial.X - Polynomial.C z) := by
    have hdvd : (∏ z ∈ rootsFinset n, (Polynomial.X - Polynomial.C z)) ∣ P := by
      refine Finset.prod_dvd_of_coprime (fun z _ w _ hzw => ?_) (fun z hz => ?_)
      · exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hzw
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp [P, (mem_rootsFinset_iff hn z).mp hz]
    have hmon2 : (∏ z ∈ rootsFinset n, (Polynomial.X - Polynomial.C z)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun z _ => Polynomial.monic_X_sub_C z
    have hdeg2 : (∏ z ∈ rootsFinset n, (Polynomial.X - Polynomial.C z)).natDegree =
        P.natDegree := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun z _ => Polynomial.monic_X_sub_C z)]
      have hPdeg : P.natDegree = n := by
        simpa [P] using (Polynomial.natDegree_X_pow_sub_C (n := n) (r := (1 : ℂ)))
      simp [hPdeg, rootsFinset_card hn]
    rcases hdvd with ⟨Q, hQ⟩
    have hQne : Q ≠ 0 := fun h => hPne (by rw [hQ, h, mul_zero])
    have hdegQ : Q.natDegree = 0 := by
      have hd := Polynomial.natDegree_mul hmon2.ne_zero hQne
      rw [← hQ, hdeg2] at hd
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdegQ] at hQ
    have hlc : Q.coeff 0 = 1 := by
      have h := congrArg Polynomial.leadingCoeff hQ
      rw [hPmon.leadingCoeff, Polynomial.leadingCoeff_mul, hmon2.leadingCoeff, one_mul,
        Polynomial.leadingCoeff_C] at h
      exact h.symm
    rw [hQ, hlc, map_one, mul_one]
  rw [← Finset.mul_prod_erase _ _ h1mem, map_one] at hfac
  have hgeomP : P = (Polynomial.X - 1) * ∑ k ∈ Finset.range n, (Polynomial.X : Polynomial ℂ) ^ k :=
    (mul_geom_sum Polynomial.X n).symm
  have hX1 : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hquot : ∏ z ∈ (rootsFinset n).erase 1, (Polynomial.X - Polynomial.C z) =
      ∑ k ∈ Finset.range n, (Polynomial.X : Polynomial ℂ) ^ k :=
    mul_left_cancel₀ hX1 (hfac.symm.trans hgeomP)
  have heval := congrArg (Polynomial.eval (1 : ℂ)) hquot
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using heval

private theorem prod_sub_other_roots {n : ℕ} (hn : 1 ≤ n) {w : ℂ}
    (hw : w ∈ rootsFinset n) :
    ∏ z ∈ (rootsFinset n).erase w, (w - z) = (n : ℂ) * w⁻¹ := by
  have hwn : w ^ n = 1 := (mem_rootsFinset_iff hn w).mp hw
  have hwne : w ≠ 0 := mem_rootsFinset_ne_zero hn hw
  have hbij : ∏ z ∈ (rootsFinset n).erase w, (w - z) =
      ∏ u ∈ (rootsFinset n).erase 1, (w * (1 - u)) := by
    symm
    refine Finset.prod_bij (fun u _ => w * u) ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_erase.mp hu with ⟨hu1, hur⟩
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro h; apply hu1; exact mul_left_cancel₀ hwne (h.trans (mul_one w).symm)
      · rw [mem_rootsFinset_iff hn, mul_pow, hwn, one_mul]
        exact (mem_rootsFinset_iff hn u).mp hur
    · intro u₁ _ u₂ _ h; exact mul_left_cancel₀ hwne h
    · intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzw, hzr⟩
      refine ⟨w⁻¹ * z, Finset.mem_erase.mpr ⟨?_, ?_⟩, by field_simp⟩
      · intro h; apply hzw
        have := congrArg (w * ·) h
        field_simp at this
        exact this
      · rw [mem_rootsFinset_iff hn, mul_pow, inv_pow, hwn, inv_one, one_mul]
        exact (mem_rootsFinset_iff hn z).mp hzr
    · intro u _; ring
  have h1mem : (1 : ℂ) ∈ rootsFinset n := (mem_rootsFinset_iff hn 1).mpr (one_pow n)
  have hcard : ((rootsFinset n).erase 1).card = n - 1 := by
    rw [Finset.card_erase_of_mem h1mem, rootsFinset_card hn]
  rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, hcard, prod_one_sub_roots hn]
  have hwpow : w ^ (n - 1) = w⁻¹ := by
    apply mul_left_cancel₀ hwne
    rw [← pow_succ', Nat.sub_add_cancel hn, hwn, mul_inv_cancel₀ hwne]
  rw [hwpow, mul_comm]

private theorem prod_rootsFinset_sq {n : ℕ} (hn : 1 ≤ n) :
    (∏ z ∈ rootsFinset n, z) ^ 2 = 1 := by
  have hζ := isPrimitiveRoot_primRoot hn
  have hinj : Set.InjOn (fun a : ℕ => primRoot n ^ a) (Finset.range n) := hζ.injOn_pow
  rw [rootsFinset, Finset.prod_image hinj, Finset.prod_pow_eq_pow_sum, ← pow_mul,
    mul_comm _ 2, sum_range_eq n, pow_mul, hζ.pow_eq_one, one_pow]

private def chainDen (z₀ : ℂ) : List ℂ → ℂ
  | [] => 1
  | [a] => z₀ - a
  | a :: b :: rest => (b - a) * chainDen z₀ (b :: rest)

private theorem chainDen_ne_zero {z₀ : ℂ} :
    ∀ {l : List ℂ}, l.Nodup → z₀ ∉ l → chainDen z₀ l ≠ 0
  | [], _, _ => one_ne_zero
  | [a], _, hz => sub_ne_zero.mpr fun h => hz (by simp [h])
  | a :: b :: rest, hnd, hz => by
    have hab : b - a ≠ 0 := sub_ne_zero.mpr fun h =>
      (List.nodup_cons.mp hnd).1 (by simp [h.symm])
    have htail : chainDen z₀ (b :: rest) ≠ 0 :=
      chainDen_ne_zero (List.nodup_cons.mp hnd).2 (fun h => hz (List.mem_cons_of_mem a h))
    exact mul_ne_zero hab htail

private theorem sum_insertIdx_chainDen_inv {z₀ x : ℂ} (hxz : x ≠ z₀) :
    ∀ (p : List ℂ), p.Nodup → z₀ ∉ p → x ∉ p →
      ∑ k ∈ Finset.range (p.length + 1), (chainDen z₀ (p.insertIdx k x))⁻¹ =
        (z₀ - x)⁻¹ * (chainDen z₀ p)⁻¹
  | [], _, _, _ => by simp [chainDen]
  | [a], _, hz, hx => by
    have haz : z₀ - a ≠ 0 := sub_ne_zero.mpr fun h => hz (by simp [h])
    have hzx : z₀ - x ≠ 0 := sub_ne_zero.mpr hxz.symm
    have hax : a - x ≠ 0 := sub_ne_zero.mpr fun h => hx (by simp [h])
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h => hx (by simp [h.symm])
    simp only [List.length_singleton, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      List.insertIdx_zero, List.insertIdx_succ_cons, chainDen]
    field_simp
    ring
  | a :: b :: qs, hnd, hz, hx => by
    have hnd_tail : (b :: qs).Nodup := (List.nodup_cons.mp hnd).2
    have hz_tail : z₀ ∉ b :: qs := fun h => hz (List.mem_cons_of_mem a h)
    have hx_tail : x ∉ b :: qs := fun h => hx (List.mem_cons_of_mem a h)
    have ih := sum_insertIdx_chainDen_inv hxz (b :: qs) hnd_tail hz_tail hx_tail
    simp only [List.length_cons] at ih ⊢
    rw [Finset.sum_range_succ'] at ih
    simp only [List.insertIdx_zero, chainDen] at ih
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [List.insertIdx_zero, List.insertIdx_succ_cons, chainDen]
    have htail_rw : ∑ k ∈ Finset.range (qs.length + 1),
        ((b - a) * chainDen z₀ (b :: qs.insertIdx k x))⁻¹ =
        (b - a)⁻¹ * ∑ k ∈ Finset.range (qs.length + 1),
          (chainDen z₀ ((b :: qs).insertIdx (k + 1) x))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [List.insertIdx_succ_cons, mul_inv]
    rw [htail_rw]
    have hsum_rest : ∑ k ∈ Finset.range (qs.length + 1),
        (chainDen z₀ ((b :: qs).insertIdx (k + 1) x))⁻¹ =
        (z₀ - x)⁻¹ * (chainDen z₀ (b :: qs))⁻¹ - ((b - x) * chainDen z₀ (b :: qs))⁻¹ :=
      eq_sub_of_add_eq ih
    rw [hsum_rest]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr fun h =>
      (List.nodup_cons.mp hnd).1 (by simp [h.symm])
    have hax : a - x ≠ 0 := sub_ne_zero.mpr fun h => hx (by simp [h])
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h => hx (by simp [h.symm])
    have hbx : b - x ≠ 0 := sub_ne_zero.mpr fun h => hx_tail (by simp [h])
    have hzx : z₀ - x ≠ 0 := sub_ne_zero.mpr hxz.symm
    have hcd : chainDen z₀ (b :: qs) ≠ 0 := chainDen_ne_zero hnd_tail hz_tail
    field_simp
    ring

private theorem sum_perm_chainDen_inv (z₀ : ℂ) :
    ∀ {m : ℕ} (v : Fin m → ℂ), Function.Injective v → (∀ i, v i ≠ z₀) →
      ∑ π : Equiv.Perm (Fin m), (chainDen z₀ (List.ofFn fun i : Fin m => v (π i)))⁻¹ =
        ∏ i : Fin m, (z₀ - v i)⁻¹
  | 0, _, _, _ => by simp [chainDen]
  | m + 1, v, hv, hne => by
    let v' : Fin m → ℂ := fun i => v i.succ
    have hv' : Function.Injective v' := fun i j h => Fin.succ_inj.mp (hv h)
    have hne' : ∀ i, v' i ≠ z₀ := fun i => hne i.succ
    have ih := sum_perm_chainDen_inv z₀ v' hv' hne'
    let insPerm : Fin (m + 1) × Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) :=
      fun ⟨k, τ⟩ =>
        { toFun := fun i =>
            if hik : i.1 < k.1 then (τ ⟨i.1, by have := k.2; omega⟩).succ
            else if hie : i.1 = k.1 then 0
            else (τ ⟨i.1 - 1, by have := i.2; have := k.2; omega⟩).succ
          invFun := Fin.cases k (fun j => k.succAbove (τ.symm j))
          left_inv := fun i => by
            by_cases hik : i.1 < k.1
            · simp only [dif_pos hik, Fin.cases_succ, Equiv.symm_apply_apply,
                Fin.succAbove]
              have hcs : (⟨i.1, by have := k.2; omega⟩ : Fin m).castSucc < k := hik
              rw [if_pos hcs]; rfl
            · by_cases hie : i.1 = k.1
              · simp only [dif_neg hik, dif_pos hie, Fin.cases_zero]
                exact (Fin.ext hie).symm
              · simp only [dif_neg hik, dif_neg hie, Fin.cases_succ,
                  Equiv.symm_apply_apply, Fin.succAbove]
                have hncs : ¬ (⟨i.1 - 1,
                    by have := i.2; have := k.2; omega⟩ : Fin m).castSucc < k := by
                  change ¬ i.1 - 1 < k.1; omega
                rw [if_neg hncs]
                ext; simp; omega
          right_inv := fun x => by
            refine Fin.cases ?_ (fun j => ?_) x
            · simp
            · dsimp only [Fin.cases_succ]
              set u : Fin (m + 1) := k.succAbove (τ.symm j)
              by_cases hlt : (τ.symm j).castSucc < k
              · have hu : u.1 = (τ.symm j).1 := by
                  simp only [u, Fin.succAbove, if_pos hlt]; rfl
                have hlt' : u.1 < k.1 := by rw [hu]; exact hlt
                rw [dif_pos hlt']
                exact congrArg Fin.succ (by
                  have hfe : (⟨u.1, by have := k.2; omega⟩ : Fin m) = τ.symm j := Fin.ext hu
                  rw [hfe, Equiv.apply_symm_apply])
              · have hu : u.1 = (τ.symm j).1 + 1 := by
                  simp only [u, Fin.succAbove, if_neg hlt]; rfl
                have hlt0 : ¬ (τ.symm j).1 < k.1 := hlt
                have hge : ¬ u.1 < k.1 := by omega
                have hne' : u.1 ≠ k.1 := by omega
                rw [dif_neg hge, dif_neg hne']
                exact congrArg Fin.succ (by
                  have hfe : (⟨u.1 - 1, by have := u.2; have := k.2; omega⟩ : Fin m) =
                      τ.symm j := Fin.ext (by dsimp only; omega)
                  rw [hfe, Equiv.apply_symm_apply]) }
    have hins_inj : Function.Injective insPerm := by
      rintro ⟨k₁, τ₁⟩ ⟨k₂, τ₂⟩ heq
      have hk : k₁ = k₂ := by
        have h1 : (insPerm (k₁, τ₁)).symm 0 = k₁ := rfl
        have h2 : (insPerm (k₂, τ₂)).symm 0 = k₂ := rfl
        rw [← h1, ← h2, heq]
      subst hk
      refine Prod.ext rfl (Equiv.ext fun j => ?_)
      have hj := Equiv.congr_fun heq (k₁.succAbove j)
      by_cases hlt : j.1 < k₁.1
      · have hval : (k₁.succAbove j).1 = j.1 := by
          simp only [Fin.succAbove]
          rw [if_pos (show j.castSucc < k₁ from hlt)]; rfl
        have hlt' : (k₁.succAbove j).1 < k₁.1 := by rw [hval]; exact hlt
        simp only [insPerm, Equiv.coe_fn_mk, dif_pos hlt', Fin.succ_inj] at hj
        simpa [hval] using hj
      · have hval : (k₁.succAbove j).1 = j.1 + 1 := by
          simp only [Fin.succAbove]
          rw [if_neg (show ¬ j.castSucc < k₁ from hlt)]; rfl
        have h1' : ¬ (k₁.succAbove j).1 < k₁.1 := by omega
        have h2' : (k₁.succAbove j).1 ≠ k₁.1 := by omega
        simp only [insPerm, Equiv.coe_fn_mk, dif_neg h1', dif_neg h2', Fin.succ_inj] at hj
        simpa [hval] using hj
    have hcard_eq : Fintype.card (Fin (m + 1) × Equiv.Perm (Fin m)) =
        Fintype.card (Equiv.Perm (Fin (m + 1))) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Fintype.card_perm,
        Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ]
    let e : Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
      Equiv.ofBijective insPerm ((Fintype.bijective_iff_injective_and_card insPerm).mpr
        ⟨hins_inj, hcard_eq⟩)
    have hbij2 : ∑ π : Equiv.Perm (Fin (m + 1)),
        (chainDen z₀ (List.ofFn fun i : Fin (m + 1) => v (π i)))⁻¹ =
        ∑ τ : Equiv.Perm (Fin m), (z₀ - v 0)⁻¹ *
          (chainDen z₀ (List.ofFn fun j : Fin m => v' (τ j)))⁻¹ := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      let p : List ℂ := List.ofFn fun j : Fin m => v' (τ j)
      have hstep : ∀ k : Fin (m + 1),
          List.ofFn (fun i : Fin (m + 1) => v (e (k, τ) i)) = p.insertIdx k.1 (v 0) := by
        intro k
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_insertIdx]
          simp [p, Nat.le_of_lt_succ k.2]
        · intro i hi1 _
          rw [List.getElem_ofFn]
          have hil : i < m + 1 := by simpa using hi1
          by_cases hik : i < k.1
          · rw [List.getElem_insertIdx_of_lt hik]
            simp only [e, insPerm, Equiv.ofBijective_apply, Equiv.coe_fn_mk, dif_pos hik,
              p, v', List.getElem_ofFn]
          · by_cases hie : i = k.1
            · subst hie
              rw [List.getElem_insertIdx_self]
              simp [e, insPerm]
            · have hgt : k.1 < i := by omega
              rw [List.getElem_insertIdx_of_gt hgt]
              simp only [e, insPerm, Equiv.ofBijective_apply, Equiv.coe_fn_mk, dif_neg hik,
                dif_neg hie, p, v', List.getElem_ofFn]
      have hsumk : ∑ k : Fin (m + 1),
          (chainDen z₀ (List.ofFn fun i : Fin (m + 1) => v (e (k, τ) i)))⁻¹ =
          ∑ k ∈ Finset.range (p.length + 1), (chainDen z₀ (p.insertIdx k (v 0)))⁻¹ := by
        simp_rw [hstep]
        have hlen : p.length = m := by simp [p]
        rw [hlen]
        exact Fin.sum_univ_eq_sum_range (fun k => (chainDen z₀ (p.insertIdx k (v 0)))⁻¹) (m + 1)
      rw [hsumk]
      have hp_nd : p.Nodup := by
        rw [List.nodup_ofFn]
        exact hv'.comp τ.injective
      have hp_z : z₀ ∉ p := by
        intro hmem
        rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
        exact hne' (τ j) hj
      have hp_x : v 0 ∉ p := by
        intro hmem
        rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
        exact Fin.succ_ne_zero _ (hv hj)
      exact sum_insertIdx_chainDen_inv (hne 0) p hp_nd hp_z hp_x
    rw [hbij2, ← Finset.mul_sum, ih, Fin.prod_univ_succ]

private def blockIdxVal (r a : ℕ) : ℕ :=
  if a < 2 * r then a / 2 else if a = 2 * r then r else (a + 1) / 2

private def blockIdx {n : ℕ} (r : Fin n) (a : Fin (2 * n - 1)) : Fin n :=
  ⟨blockIdxVal r.1 a.1,
    by have := r.2; have := a.2; simp only [blockIdxVal]; split_ifs <;> omega⟩

private theorem blockIdx_mono {n : ℕ} (r : Fin n) {a b : Fin (2 * n - 1)} (hab : a.1 ≤ b.1) :
    (blockIdx r a).1 ≤ (blockIdx r b).1 := by
  have := r.2; have := a.2; have := b.2
  simp only [blockIdx, blockIdxVal]
  split_ifs <;> omega

private theorem blockIdx_eq_imp_adj {n : ℕ} (r : Fin n) {a b : Fin (2 * n - 1)}
    (hab : a.1 ≤ b.1) (heq : blockIdx r a = blockIdx r b) : b.1 ≤ a.1 + 1 := by
  have hv := congrArg Fin.val heq
  have := r.2; have := a.2; have := b.2
  simp only [blockIdx, blockIdxVal] at hv
  split_ifs at hv <;> omega

private theorem blockIdx_last {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    blockIdx r ⟨2 * n - 2, by omega⟩ = ⟨n - 1, by omega⟩ := by
  ext
  have hr := r.2
  simp only [blockIdx, blockIdxVal]
  split_ifs <;> omega

private theorem blockIdx_fiber_card {n : ℕ} (r i : Fin n) :
    (Finset.univ.filter fun a : Fin (2 * n - 1) => blockIdx r a = i).card =
      if i = r then 1 else 2 := by
  have hr := r.2
  have hi := i.2
  by_cases hir : i = r
  · subst hir
    rw [if_pos rfl]
    have hset : (Finset.univ.filter fun a : Fin (2 * n - 1) => blockIdx i a = i) =
        {⟨2 * i.1, by omega⟩} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, blockIdx, blockIdxVal]
      split_ifs <;> omega
    rw [hset, Finset.card_singleton]
  · rw [if_neg hir]
    have hne : i.1 ≠ r.1 := fun h => hir (Fin.ext h)
    by_cases hlt : i.1 < r.1
    · let a₁ : Fin (2 * n - 1) := ⟨2 * i.1, by omega⟩
      let a₂ : Fin (2 * n - 1) := ⟨2 * i.1 + 1, by omega⟩
      have hset : (Finset.univ.filter fun a : Fin (2 * n - 1) => blockIdx r a = i) =
          {a₁, a₂} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, blockIdx, blockIdxVal, a₁, a₂]
        split_ifs <;> omega
      rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; simp [a₁, a₂] at this)]
    · have hgt : r.1 < i.1 := by omega
      let a₁ : Fin (2 * n - 1) := ⟨2 * i.1 - 1, by omega⟩
      let a₂ : Fin (2 * n - 1) := ⟨2 * i.1, by omega⟩
      have hset : (Finset.univ.filter fun a : Fin (2 * n - 1) => blockIdx r a = i) =
          {a₁, a₂} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, blockIdx, blockIdxVal, a₁, a₂]
        split_ifs <;> omega
      rw [hset, Finset.card_pair
        (by intro h; have := congrArg Fin.val h; dsimp [a₁, a₂] at this; omega)]

private theorem nonadj_tiling_classification {n : ℕ} (hn : 2 ≤ n)
    (w : Fin (2 * n - 1) → ℂ)
    (hmem : ∀ a, w a ∈ rootsFinset n)
    (hlast : w ⟨2 * n - 2, by omega⟩ = 1)
    (hnadj : ∀ a b : Fin (2 * n - 1), a.1 + 2 ≤ b.1 → w a ≠ w b) :
    ∃ (r : Fin n) (u : Fin n → ℂ),
      Function.Injective u ∧ (∀ i, u i ∈ rootsFinset n) ∧
      u ⟨n - 1, by omega⟩ = 1 ∧ ∀ a, w a = u (blockIdx r a) := by
  let fib : ℂ → Finset (Fin (2 * n - 1)) := fun z => Finset.univ.filter fun a => w a = z
  have hfib_le : ∀ z ∈ rootsFinset n, (fib z).card ≤ 2 := by
    intro z _
    by_contra hgt
    have h2 : 2 < (fib z).card := by omega
    rcases Finset.one_lt_card.mp (by omega : 1 < (fib z).card) with ⟨a, ha, b, hb, hab⟩
    have h0 : 0 < (((fib z).erase a).erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha]
      omega
    rcases Finset.card_pos.mp h0 with ⟨c, hc⟩
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
    have hcf : c ∈ fib z := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    have hwa : w a = z := (Finset.mem_filter.mp ha).2
    have hwb : w b = z := (Finset.mem_filter.mp hb).2
    have hwc : w c = z := (Finset.mem_filter.mp hcf).2
    have hne_ab : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    have hne_bc : b.1 ≠ c.1 := fun h => hcb (Fin.ext h).symm
    have hne_ac : a.1 ≠ c.1 := fun h => hca (Fin.ext h).symm
    by_cases h1 : a.1 + 2 ≤ b.1
    · exact hnadj a b h1 (hwa.trans hwb.symm)
    · by_cases h2' : b.1 + 2 ≤ a.1
      · exact hnadj b a h2' (hwb.trans hwa.symm)
      · by_cases h3 : a.1 + 2 ≤ c.1
        · exact hnadj a c h3 (hwa.trans hwc.symm)
        · by_cases h4 : c.1 + 2 ≤ a.1
          · exact hnadj c a h4 (hwc.trans hwa.symm)
          · by_cases h5 : b.1 + 2 ≤ c.1
            · exact hnadj b c h5 (hwb.trans hwc.symm)
            · exact hnadj c b (by omega) (hwc.trans hwb.symm)
  have hsum_fib : ∑ z ∈ rootsFinset n, (fib z).card = 2 * n - 1 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := w) (s := (Finset.univ : Finset (Fin (2 * n - 1)))) (t := rootsFinset n)
      (fun a _ => hmem a)
    simpa [fib] using h.symm
  have hsum_def : ∑ z ∈ rootsFinset n, (2 - (fib z).card) = 1 := by
    have hadd : ∑ z ∈ rootsFinset n, (2 - (fib z).card) +
        ∑ z ∈ rootsFinset n, (fib z).card = ∑ _z ∈ rootsFinset n, 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z hz => Nat.sub_add_cancel (hfib_le z hz)
    rw [hsum_fib, Finset.sum_const, rootsFinset_card (by omega), smul_eq_mul] at hadd
    omega
  have hex1 : ∃ z₀ ∈ rootsFinset n, (fib z₀).card = 1 ∧
      ∀ z ∈ rootsFinset n, z ≠ z₀ → (fib z).card = 2 := by
    have hne0 : ∃ z₀ ∈ rootsFinset n, 2 - (fib z₀).card ≠ 0 := by
      by_contra hall
      have : ∑ z ∈ rootsFinset n, (2 - (fib z).card) = 0 :=
        Finset.sum_eq_zero fun z hz => by by_contra h; exact hall ⟨z, hz, h⟩
      omega
    rcases hne0 with ⟨z₀, hz₀, hpos⟩
    have her := (Finset.add_sum_erase (rootsFinset n) (fun z => 2 - (fib z).card) hz₀).symm
    rw [hsum_def] at her
    have hrest : ∑ z ∈ (rootsFinset n).erase z₀, (2 - (fib z).card) = 0 := by omega
    have h0val : 2 - (fib z₀).card = 1 := by omega
    refine ⟨z₀, hz₀, by have := hfib_le z₀ hz₀; omega, fun z hz hzne => ?_⟩
    have h0 := (Finset.sum_eq_zero_iff.mp hrest) z (Finset.mem_erase.mpr ⟨hzne, hz⟩)
    have := hfib_le z hz
    omega
  rcases hex1 with ⟨z₀, hz₀, hcard1, hcard2⟩
  rcases Finset.card_eq_one.mp hcard1 with ⟨s, hs⟩
  have hpair_adj : ∀ a : Fin (2 * n - 1), a ≠ s →
      ∃ b : Fin (2 * n - 1), (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧ w b = w a := by
    intro a has
    have hne : w a ≠ z₀ := by
      intro he
      have : a ∈ fib z₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, he⟩
      rw [hs, Finset.mem_singleton] at this
      exact has this
    have hc2 : (fib (w a)).card = 2 := hcard2 (w a) (hmem a) hne
    have ham : a ∈ fib (w a) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
    have hc1 : ((fib (w a)).erase a).card = 1 := by
      rw [Finset.card_erase_of_mem ham, hc2]
    rcases Finset.card_eq_one.mp hc1 with ⟨b, hb⟩
    have hbm : b ∈ (fib (w a)).erase a := by rw [hb]; exact Finset.mem_singleton_self b
    have hba : b ≠ a := (Finset.mem_erase.mp hbm).1
    have hwb : w b = w a := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hbm)).2
    have hne_val : b.1 ≠ a.1 := fun h => hba (Fin.ext h)
    have hn1 : ¬ a.1 + 2 ≤ b.1 := fun h => hnadj a b h hwb.symm
    have hn2 : ¬ b.1 + 2 ≤ a.1 := fun h => hnadj b a h hwb
    exact ⟨b, by omega, hwb⟩
  have hs_lt : s.1 < 2 * n - 1 := s.2
  have hprefix_even : ∀ k : ℕ, (hk : 2 * k ≤ s.1) →
      ∀ j, (hj : j < k) → w ⟨2 * j, by omega⟩ = w ⟨2 * j + 1, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _ j hj; exact (Nat.not_lt_zero j hj).elim
    | succ k ih =>
      intro hk j hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact ih (by omega) j hlt
      · let a : Fin (2 * n - 1) := ⟨2 * j, by omega⟩
        have has : a ≠ s := fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega
        rcases hpair_adj a has with ⟨b, hbadj, hwb⟩
        rcases hbadj with hnext | hprev
        · have hb : b = ⟨2 * j + 1, by omega⟩ := Fin.ext hnext
          rw [← hb]; exact hwb.symm
        · cases j with
          | zero => dsimp [a] at hprev; omega
          | succ k' =>
            have hprev_eq := ih (by omega) k' (Nat.lt_succ_self k')
            have hb : b = ⟨2 * k' + 1, by omega⟩ :=
              Fin.ext (by change 2 * (k' + 1) = b.1 + 1 at hprev; dsimp only; omega)
            rw [hb] at hwb
            exact (hnadj ⟨2 * k', by omega⟩ a (by dsimp [a]; omega)
              (hprev_eq.trans hwb)).elim
  have hs_even : s.1 % 2 = 0 := by
    by_contra hodd
    set k := s.1 / 2
    have hsk : s.1 = 2 * k + 1 := by omega
    have hpr := hprefix_even k (by omega)
    let a : Fin (2 * n - 1) := ⟨2 * k, by omega⟩
    have has : a ≠ s := fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega
    rcases hpair_adj a has with ⟨b, hbadj, hwb⟩
    rcases hbadj with hnext | hprev
    · have hbs : b = s := Fin.ext (by dsimp [a] at hnext; omega)
      rw [hbs] at hwb
      have hws : w s = z₀ := by
        have : s ∈ fib z₀ := by rw [hs]; exact Finset.mem_singleton_self s
        exact (Finset.mem_filter.mp this).2
      have ham : a ∈ fib z₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hwb.symm.trans hws⟩
      rw [hs, Finset.mem_singleton] at ham
      exact has ham
    · cases hkeq : k with
      | zero => dsimp [a] at hprev; omega
      | succ k' =>
        have hpe := hpr k' (by omega)
        have ha : a.1 = 2 * (k' + 1) := by dsimp only [a]; rw [hkeq]
        have hb : b = ⟨2 * k' + 1, by omega⟩ :=
          Fin.ext (by rw [ha] at hprev; dsimp only; omega)
        rw [hb] at hwb
        exact hnadj ⟨2 * k', by omega⟩ a (by dsimp [a]; omega) (hpe.trans hwb)
  let r : Fin n := ⟨s.1 / 2, by omega⟩
  have hr_lt : r.1 < n := r.2
  have hsr : s.1 = 2 * r.1 := by dsimp [r]; omega
  have hleft : ∀ j, (hj : j < r.1) →
      w ⟨2 * j, by omega⟩ = w ⟨2 * j + 1, by omega⟩ :=
    hprefix_even r.1 (by omega)
  have hright : ∀ m : ℕ, (hm : r.1 + m < n) →
      ∀ t, (ht : t < m) →
        w ⟨2 * (r.1 + t) + 1, by omega⟩ = w ⟨2 * (r.1 + t) + 2, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _ t ht; exact (Nat.not_lt_zero t ht).elim
    | succ m ih =>
      intro hm t ht
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · exact ih (by omega) t hlt
      · let a : Fin (2 * n - 1) := ⟨2 * (r.1 + t) + 1, by omega⟩
        have has : a ≠ s := fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega
        rcases hpair_adj a has with ⟨b, hbadj, hwb⟩
        rcases hbadj with hnext | hprev
        · have hb : b = ⟨2 * (r.1 + t) + 2, by omega⟩ := Fin.ext hnext
          rw [← hb]; exact hwb.symm
        · cases t with
          | zero =>
            have hbs : b = s := Fin.ext (by dsimp [a] at hprev; omega)
            rw [hbs] at hwb
            have hws : w s = z₀ := by
              have : s ∈ fib z₀ := by rw [hs]; exact Finset.mem_singleton_self s
              exact (Finset.mem_filter.mp this).2
            have ham : a ∈ fib z₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hwb.symm.trans hws⟩
            rw [hs, Finset.mem_singleton] at ham
            exact (has ham).elim
          | succ m' =>
            have hpe := ih (by omega) m' (Nat.lt_succ_self m')
            have hb : b = ⟨2 * (r.1 + m') + 2, by omega⟩ :=
              Fin.ext (by
                change 2 * (r.1 + (m' + 1)) + 1 = b.1 + 1 at hprev; dsimp only; omega)
            rw [hb] at hwb
            exact (hnadj ⟨2 * (r.1 + m') + 1, by omega⟩ a (by dsimp [a]; omega)
              (hpe.trans hwb)).elim
  let u : Fin n → ℂ := fun i =>
    if hi : i.1 ≤ r.1 then w ⟨2 * i.1, by have := i.2; omega⟩
    else w ⟨2 * i.1 - 1, by have := i.2; omega⟩
  have hwu : ∀ a : Fin (2 * n - 1), w a = u (blockIdx r a) := by
    intro a
    by_cases h1 : a.1 < 2 * r.1
    · have hbi : blockIdx r a = ⟨a.1 / 2, by omega⟩ := by
        ext; simp [blockIdx, blockIdxVal, if_pos h1]
      rw [hbi]
      have hle : a.1 / 2 ≤ r.1 := by omega
      simp only [u, dif_pos hle]
      by_cases hev : a.1 % 2 = 0
      · congr 1; ext; dsimp; omega
      · have hpe := hleft (a.1 / 2) (by omega)
        have haeq : a = ⟨2 * (a.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact (congrArg w haeq).trans hpe.symm
    · by_cases h2 : a.1 = 2 * r.1
      · have hbi : blockIdx r a = r := by
          ext; simp [blockIdx, blockIdxVal, h2]
        rw [hbi]
        simp only [u, dif_pos le_rfl]
        congr 1; ext; exact h2
      · have hgt : 2 * r.1 < a.1 := by omega
        have hbi : blockIdx r a = ⟨(a.1 + 1) / 2, by have := a.2; omega⟩ := by
          ext; simp [blockIdx, blockIdxVal, if_neg h1, if_neg h2]
        rw [hbi]
        have hnle : ¬ (a.1 + 1) / 2 ≤ r.1 := by omega
        simp only [u, dif_neg hnle]
        by_cases hodd : a.1 % 2 = 1
        · congr 1; ext; dsimp; omega
        · set t := (a.1 + 1) / 2 - 1 - r.1
          have hrt : r.1 + (t + 1) < n := by have := a.2; omega
          have hpe := hright (t + 1) hrt t (Nat.lt_succ_self t)
          have ha1 : a = ⟨2 * (r.1 + t) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have ha2 : (⟨2 * ((a.1 + 1) / 2) - 1, by have := a.2; omega⟩ : Fin (2 * n - 1)) =
              ⟨2 * (r.1 + t) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          exact (congrArg w ha1).trans (hpe.symm.trans (congrArg w ha2).symm)
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (by have : i.1 ≠ j.1 := fun h => hne (Fin.ext h); omega)
    let ai : Fin (2 * n - 1) := if i.1 ≤ r.1 then ⟨2 * i.1, by have := i.2; omega⟩
      else ⟨2 * i.1 - 1, by have := i.2; omega⟩
    let aj : Fin (2 * n - 1) := ⟨2 * j.1, by have := j.2; omega⟩
    have hbi : blockIdx r ai = i := by
      by_cases hi : i.1 ≤ r.1
      · ext; have := i.2; have := r.2
        simp only [ai, if_pos hi, blockIdx, blockIdxVal]; split_ifs <;> omega
      · ext; have := i.2; have := r.2
        simp only [ai, if_neg hi, blockIdx, blockIdxVal]; split_ifs <;> omega
    have hbj : blockIdx r aj = j := by
      ext; have := j.2; have := r.2
      simp only [aj, blockIdx, blockIdxVal]; split_ifs <;> omega
    have hle2 : ai.1 + 2 ≤ aj.1 := by
      by_cases hi : i.1 ≤ r.1
      · simp only [ai, if_pos hi, aj]; omega
      · simp only [ai, if_neg hi, aj]; omega
    exact hnadj ai aj hle2 (by rw [hwu ai, hwu aj, hbi, hbj, hij])
  have hu_mem : ∀ i, u i ∈ rootsFinset n := by
    intro i
    by_cases hi : i.1 ≤ r.1
    · simp only [u, dif_pos hi]; exact hmem _
    · simp only [u, dif_neg hi]; exact hmem _
  have hu_last : u ⟨n - 1, by omega⟩ = 1 := by
    have h := hwu ⟨2 * n - 2, by omega⟩
    rw [hlast, blockIdx_last hn r] at h
    exact h.symm
  exact ⟨r, u, hu_inj, hu_mem, hu_last, hwu⟩

private theorem block_nonadj_prod_eval {n : ℕ} (hn : 2 ≤ n) (r : Fin n)
    (u : Fin n → ℂ) (hu_inj : Function.Injective u) (hu_mem : ∀ i, u i ∈ rootsFinset n)
    (hu_last : u ⟨n - 1, by omega⟩ = 1) :
    let w : Fin (2 * n - 1) → ℂ := fun a => u (blockIdx r a)
    (∏ j : Fin (2 * n - 2), w ⟨j.1, by omega⟩ ^ 2) *
      (∏ a : Fin (2 * n - 1), ∏ b : Fin (2 * n - 1),
        if a.1 + 2 ≤ b.1 then w b - w a else 1) =
    ((n : ℂ) ^ (2 * n - 2)) *
      (chainDen 1 (List.ofFn fun i : Fin (n - 1) => u ⟨i.1, by omega⟩))⁻¹ := by
  intro w
  have hw_last : w ⟨2 * n - 2, by omega⟩ = 1 := by
    simp only [w, blockIdx_last hn r, hu_last]
  have hu_img : Finset.univ.image u = rootsFinset n :=
    Finset.eq_of_subset_of_card_le
      (fun z hz => by rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact hu_mem i)
      (by rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin,
        rootsFinset_card (by omega)])
  have hpref : ∏ j : Fin (2 * n - 2), w ⟨j.1, by omega⟩ ^ 2 = (u r)⁻¹ ^ 2 := by
    have hfull : ∏ a : Fin (2 * n - 1), w a ^ 2 =
        ∏ j : Fin (2 * n - 2), w ⟨j.1, by omega⟩ ^ 2 := by
      have heq : 2 * n - 1 = (2 * n - 2) + 1 := by omega
      let e : Fin ((2 * n - 2) + 1) ≃ Fin (2 * n - 1) := finCongr heq.symm
      rw [← Equiv.prod_comp e (fun a => w a ^ 2), Fin.prod_univ_castSucc]
      have hl : w (e (Fin.last (2 * n - 2))) = 1 := hw_last
      rw [hl, one_pow, mul_one]
      rfl
    rw [← hfull, ← Finset.prod_fiberwise_of_maps_to
      (g := blockIdx r) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ i : Fin n,
        ∏ a ∈ Finset.univ.filter (fun a : Fin (2 * n - 1) => blockIdx r a = i), w a ^ 2 =
        u i ^ (2 * if i = r then 1 else 2) := by
      intro i
      have hcongr : ∀ a ∈ Finset.univ.filter (fun a : Fin (2 * n - 1) => blockIdx r a = i),
          w a ^ 2 = u i ^ 2 := fun a ha => by simp [w, (Finset.mem_filter.mp ha).2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, blockIdx_fiber_card r i, pow_mul]
    simp_rw [hfib]
    have hmul : (u r) ^ 2 * ∏ i : Fin n, u i ^ (2 * if i = r then 1 else 2) =
        ((∏ i : Fin n, u i) ^ 2) ^ 2 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => u i ^ (2 * if i = r then 1 else 2))
          (Finset.mem_univ r), if_pos rfl, ← mul_assoc, ← pow_add]
      have h4 : ∏ i : Fin n, u i ^ 4 = ((∏ i : Fin n, u i) ^ 2) ^ 2 := by
        rw [← pow_mul, Finset.prod_pow]
      rw [← h4, ← Finset.mul_prod_erase Finset.univ (fun i : Fin n => u i ^ 4) (Finset.mem_univ r)]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.mem_erase.mp hi).1]
    have hpsq : (∏ i : Fin n, u i) ^ 2 = 1 := by
      have hp : ∏ i : Fin n, u i = ∏ z ∈ rootsFinset n, z := by
        rw [← hu_img, Finset.prod_image fun _ _ _ _ h => hu_inj h]
      rw [hp, prod_rootsFinset_sq (by omega)]
    rw [hpsq, one_pow] at hmul
    have hurnz : u r ≠ 0 := mem_rootsFinset_ne_zero (by omega) (hu_mem r)
    apply mul_left_cancel₀ (pow_ne_zero 2 hurnz)
    rw [hmul, ← mul_pow, mul_inv_cancel₀ hurnz, one_pow]
  let chain : ℂ := ∏ i : Fin (n - 1), (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩)
  have hchain_eq : chain = chainDen 1 (List.ofFn fun i : Fin (n - 1) => u ⟨i.1, by omega⟩) := by
    have haux : ∀ (k : ℕ) (g : Fin (k + 1) → ℂ),
        chainDen (g (Fin.last k)) (List.ofFn fun i : Fin k => g i.castSucc) =
          ∏ i : Fin k, (g i.succ - g i.castSucc) := by
      intro k
      induction k with
      | zero => intro g; simp [chainDen]
      | succ k ih =>
        intro g
        cases k with
        | zero => simp [chainDen]
        | succ k' =>
          have hfn : (List.ofFn fun i : Fin (k' + 2) => g i.castSucc) =
              g 0 :: g 1 :: List.ofFn (fun i : Fin k' => g i.succ.succ.castSucc) := by
            rw [List.ofFn_succ, List.ofFn_succ]; rfl
          rw [hfn, chainDen, Fin.prod_univ_succ]
          have htail := ih (fun j : Fin (k' + 2) => g j.succ)
          have htail_list : (List.ofFn fun j : Fin (k' + 1) => g j.castSucc.succ) =
              g 1 :: List.ofFn (fun i : Fin k' => g i.succ.succ.castSucc) := by
            rw [List.ofFn_succ]; rfl
          rw [htail_list] at htail
          have hlast : g (Fin.last (k' + 1)).succ = g (Fin.last (k' + 2)) := rfl
          rw [hlast] at htail
          rw [htail]
          rfl
    have heq := haux (n - 1) (fun j : Fin ((n - 1) + 1) => u ⟨j.1, by omega⟩)
    simp only [Fin.val_last, hu_last] at heq
    exact heq.symm
  have hchain_ne : chain ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun h =>
      by have := congrArg Fin.val (hu_inj h); dsimp at this; omega
  have hQ_mul :
      (∏ a : Fin (2 * n - 1), ∏ b : Fin (2 * n - 1),
        if a.1 + 2 ≤ b.1 then w b - w a else 1) * chain =
      ∏ i : Fin n, ∏ k : Fin n,
        if i.1 < k.1 then
          (u k - u i) ^ ((if i = r then 1 else 2) * (if k = r then 1 else 2))
        else 1 := by
    let P_all : Finset (Fin (2 * n - 1) × Fin (2 * n - 1)) :=
      Finset.univ.filter fun p => (blockIdx r p.1).1 < (blockIdx r p.2).1
    let P_nadj : Finset (Fin (2 * n - 1) × Fin (2 * n - 1)) :=
      Finset.univ.filter fun p => p.1.1 + 2 ≤ p.2.1
    let P_adj : Finset (Fin (2 * n - 1) × Fin (2 * n - 1)) :=
      Finset.univ.filter fun p => p.2.1 = p.1.1 + 1 ∧ (blockIdx r p.1).1 < (blockIdx r p.2).1
    have hunion : P_all = P_nadj ∪ P_adj := by
      ext p
      simp only [P_all, P_nadj, P_adj, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
        true_and]
      constructor
      · intro hlt
        have hab : p.1.1 < p.2.1 := by
          by_contra hge
          have hm := blockIdx_mono r (a := p.2) (b := p.1) (by omega)
          omega
        by_cases h2 : p.1.1 + 2 ≤ p.2.1
        · exact Or.inl h2
        · exact Or.inr ⟨by omega, hlt⟩
      · rintro (h2 | ⟨_, hlt⟩)
        · have hm := blockIdx_mono r (a := p.1) (b := p.2) (by omega)
          have hne : blockIdx r p.1 ≠ blockIdx r p.2 := fun he => by
            have := blockIdx_eq_imp_adj r (by omega) he; omega
          have hnv : (blockIdx r p.1).1 ≠ (blockIdx r p.2).1 := fun h => hne (Fin.ext h)
          omega
        · exact hlt
    have hdisj : Disjoint P_nadj P_adj :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2.1
        omega
    have hlhs1 : (∏ a : Fin (2 * n - 1), ∏ b : Fin (2 * n - 1),
        if a.1 + 2 ≤ b.1 then w b - w a else 1) = ∏ p ∈ P_nadj, (w p.2 - w p.1) := by
      rw [← Fintype.prod_prod_type', ← Finset.prod_filter]
    have hlhs2 : chain = ∏ p ∈ P_adj, (w p.2 - w p.1) := by
      dsimp only [chain]
      let bdry : Fin (n - 1) → Fin (2 * n - 1) × Fin (2 * n - 1) := fun i =>
        if i.1 < r.1 then (⟨2 * i.1 + 1, by have := i.2; omega⟩,
          ⟨2 * i.1 + 2, by have := i.2; omega⟩)
        else (⟨2 * i.1, by have := i.2; omega⟩, ⟨2 * i.1 + 1, by have := i.2; omega⟩)
      have hb1 : ∀ i : Fin (n - 1), (blockIdx r (bdry i).1).1 = i.1 := by
        intro i
        have := i.2; have := r.2
        by_cases hi : i.1 < r.1
        · simp only [bdry, if_pos hi, blockIdx, blockIdxVal]; split_ifs <;> omega
        · simp only [bdry, if_neg hi, blockIdx, blockIdxVal]; split_ifs <;> omega
      have hb2 : ∀ i : Fin (n - 1), (blockIdx r (bdry i).2).1 = i.1 + 1 := by
        intro i
        have := i.2; have := r.2
        by_cases hi : i.1 < r.1
        · simp only [bdry, if_pos hi, blockIdx, blockIdxVal]; split_ifs <;> omega
        · simp only [bdry, if_neg hi, blockIdx, blockIdxVal]; split_ifs <;> omega
      refine Finset.prod_bij (fun i _ => bdry i) ?_ ?_ ?_ ?_
      · intro i _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rw [hb1, hb2]; omega⟩
        by_cases hi : i.1 < r.1 <;> simp [bdry, hi]
      · intro i₁ _ i₂ _ h
        apply Fin.ext
        rw [← hb1 i₁, ← hb1 i₂, h]
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hadj, hblt⟩
        have hilt : (blockIdx r p.1).1 < n - 1 := by
          have := (blockIdx r p.2).2; omega
        let i : Fin (n - 1) := ⟨(blockIdx r p.1).1, hilt⟩
        refine ⟨i, Finset.mem_univ i, ?_⟩
        have hpa : p.1.1 = (bdry i).1.1 := by
          have hbi : (blockIdx r p.1).1 = i.1 := rfl
          have hbi2 : i.1 < (blockIdx r p.2).1 := hblt
          have := r.2; have := p.1.2; have := p.2.2
          simp only [blockIdx, blockIdxVal] at hbi hbi2
          by_cases hi : i.1 < r.1
          · simp only [bdry, if_pos hi]; split_ifs at hbi hbi2 <;> omega
          · simp only [bdry, if_neg hi]; split_ifs at hbi hbi2 <;> omega
        have hpb : p.2.1 = (bdry i).2.1 := by
          by_cases hi : i.1 < r.1
          · simp only [bdry, if_pos hi] at hpa ⊢; omega
          · simp only [bdry, if_neg hi] at hpa ⊢; omega
        exact Prod.ext (Fin.ext hpa.symm) (Fin.ext hpb.symm)
      · intro i _
        have h1 : blockIdx r (bdry i).1 = ⟨i.1, by omega⟩ := Fin.ext (hb1 i)
        have h2 : blockIdx r (bdry i).2 = ⟨i.1 + 1, by omega⟩ := Fin.ext (hb2 i)
        simp [w, h1, h2]
    rw [hlhs1, hlhs2, ← Finset.prod_union hdisj, ← hunion]
    let Qset : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1.1 < q.2.1
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun p : Fin (2 * n - 1) × Fin (2 * n - 1) => (blockIdx r p.1, blockIdx r p.2))
      (t := Qset) (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hp).2⟩)]
    have hqprod : ∀ q ∈ Qset,
        ∏ p ∈ P_all.filter (fun p => (blockIdx r p.1, blockIdx r p.2) = q), (w p.2 - w p.1) =
        (u q.2 - u q.1) ^ ((if q.1 = r then 1 else 2) * (if q.2 = r then 1 else 2)) := by
      intro q hq
      have hlt : q.1.1 < q.2.1 := (Finset.mem_filter.mp hq).2
      have hcongr : ∀ p ∈ P_all.filter (fun p => (blockIdx r p.1, blockIdx r p.2) = q),
          w p.2 - w p.1 = u q.2 - u q.1 := by
        intro p hp
        have he := (Finset.mem_filter.mp hp).2
        simp [w, (Prod.mk.inj he).1, (Prod.mk.inj he).2]
      have hfeq : P_all.filter (fun p => (blockIdx r p.1, blockIdx r p.2) = q) =
          (Finset.univ.filter fun a => blockIdx r a = q.1) ×ˢ
          (Finset.univ.filter fun b => blockIdx r b = q.2) := by
        ext p
        simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Prod.ext_iff]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨hlt, rfl, rfl⟩
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hfeq, Finset.card_product,
        blockIdx_fiber_card r q.1, blockIdx_fiber_card r q.2]
    rw [Finset.prod_congr rfl hqprod, Finset.prod_filter, Fintype.prod_prod_type]
  have hN_eval :
      (∏ i : Fin n, ∏ k : Fin n,
        if i.1 < k.1 then
          (u k - u i) ^ ((if i = r then 1 else 2) * (if k = r then 1 else 2))
        else 1) * (∏ k ∈ Finset.univ.erase r, (u r - u k) ^ 2) =
      (n : ℂ) ^ (2 * n) := by
    have h4 :
        (∏ i : Fin n, ∏ k : Fin n,
          if i.1 < k.1 then
            (u k - u i) ^ ((if i = r then 1 else 2) * (if k = r then 1 else 2))
          else 1) * (∏ k ∈ Finset.univ.erase r, (u r - u k) ^ 2) =
        ∏ i : Fin n, ∏ k : Fin n, if i.1 < k.1 then (u k - u i) ^ 4 else 1 := by
      have hsplit : ∏ k ∈ Finset.univ.erase r, (u r - u k) ^ 2 =
          ∏ i : Fin n, ∏ k : Fin n,
            if i.1 < k.1 then (u k - u i) ^ (if i = r ∨ k = r then 2 else 0) else 1 := by
        let S : Finset (Fin n × Fin n) :=
          Finset.univ.filter fun p => p.1.1 < p.2.1 ∧ (p.1 = r ∨ p.2 = r)
        have hrhs : (∏ i : Fin n, ∏ k : Fin n,
            if i.1 < k.1 then (u k - u i) ^ (if i = r ∨ k = r then 2 else 0) else 1) =
            ∏ p ∈ S, (u p.2 - u p.1) ^ 2 := by
          rw [← Fintype.prod_prod_type']
          have h1 : ∀ p : Fin n × Fin n,
              (if p.1.1 < p.2.1 then
                (u p.2 - u p.1) ^ (if p.1 = r ∨ p.2 = r then 2 else 0) else 1) =
              if p.1.1 < p.2.1 ∧ (p.1 = r ∨ p.2 = r) then (u p.2 - u p.1) ^ 2 else 1 := by
            intro p
            by_cases h1 : p.1.1 < p.2.1 <;> by_cases h2 : p.1 = r ∨ p.2 = r <;> simp [h1, h2]
          simp_rw [h1]
          rw [← Finset.prod_filter]
        rw [hrhs]
        refine Finset.prod_bij (fun k _ => if k.1 < r.1 then (k, r) else (r, k)) ?_ ?_ ?_ ?_
        · intro k hk
          have hne : k ≠ r := (Finset.mem_erase.mp hk).1
          have hnv : k.1 ≠ r.1 := fun h => hne (Fin.ext h)
          by_cases hlt : k.1 < r.1
          · rw [if_pos hlt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, Or.inr rfl⟩
          · rw [if_neg hlt]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, Or.inl rfl⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          by_cases h1 : k₁.1 < r.1 <;> by_cases h2 : k₂.1 < r.1
          · simp only [if_pos h1, if_pos h2, Prod.mk.injEq] at heq; exact heq.1
          · simp only [if_pos h1, if_neg h2, Prod.mk.injEq] at heq
            exact ((Finset.mem_erase.mp hk₁).1 heq.1).elim
          · simp only [if_neg h1, if_pos h2, Prod.mk.injEq] at heq
            exact ((Finset.mem_erase.mp hk₂).1 heq.1.symm).elim
          · simp only [if_neg h1, if_neg h2, Prod.mk.injEq] at heq; exact heq.2
        · intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, hp1 | hp2⟩
          · refine ⟨p.2, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, ?_⟩
            · rw [h, ← hp1] at hlt; exact lt_irrefl _ hlt
            · rw [if_neg (by rw [← hp1]; omega), ← hp1]
          · refine ⟨p.1, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, ?_⟩
            · rw [h, ← hp2] at hlt; exact lt_irrefl _ hlt
            · rw [if_pos (by rw [← hp2]; exact hlt), ← hp2]
        · intro k _
          by_cases hlt : k.1 < r.1
          · simp [hlt]
          · simp only [if_neg hlt]; ring
      rw [hsplit, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hlt : i.1 < k.1
      · have hne : i ≠ k := fun h => by subst h; omega
        simp only [if_pos hlt, ← pow_add]
        congr 1
        by_cases hi : i = r <;> by_cases hk : k = r
        · exact (hne (hi.trans hk.symm)).elim
        · simp [hi, hk]
        · simp [hi, hk]
        · simp [hi, hk]
      · simp [hlt]
    rw [h4]
    have hsym : (∏ i : Fin n, ∏ k : Fin n, if i.1 < k.1 then (u k - u i) ^ 4 else 1) =
        ∏ i : Fin n, (∏ k ∈ Finset.univ.erase i, (u i - u k)) ^ 2 := by
      simp_rw [Finset.prod_pow]
      have her : ∀ i : Fin n, ∏ k ∈ Finset.univ.erase i, (u i - u k) ^ 2 =
          (∏ k : Fin n, if i.1 < k.1 then (u k - u i) ^ 2 else 1) *
          (∏ k : Fin n, if k.1 < i.1 then (u i - u k) ^ 2 else 1) := by
        intro i
        rw [← Finset.prod_mul_distrib]
        have h1 : ∏ k ∈ Finset.univ.erase i, (u i - u k) ^ 2 =
            ∏ k : Fin n, if k ≠ i then (u i - u k) ^ 2 else 1 := by
          rw [← Finset.prod_filter]
          congr 1; ext k; simp
        rw [h1]
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hlt : i.1 < k.1
        · have hne : k ≠ i := fun h => by subst h; omega
          have hn2 : ¬ k.1 < i.1 := by omega
          simp only [if_pos hne, if_pos hlt, if_neg hn2, mul_one]; ring
        · by_cases hgt : k.1 < i.1
          · have hne : k ≠ i := fun h => by subst h; omega
            simp [hne, hlt, hgt]
          · have heq : k = i := Fin.ext (by omega)
            subst heq
            simp
      symm
      rw [← Finset.prod_pow,
        Finset.prod_congr rfl fun i _ => (Finset.prod_pow _ 2 _).symm.trans (her i),
        Finset.prod_mul_distrib]
      symm
      have hswap : (∏ i : Fin n, ∏ k : Fin n, if k.1 < i.1 then (u i - u k) ^ 2 else 1) =
          ∏ i : Fin n, ∏ k : Fin n, if i.1 < k.1 then (u k - u i) ^ 2 else 1 :=
        Finset.prod_comm
      rw [hswap, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hlt : i.1 < k.1
      · simp only [if_pos hlt]; ring
      · simp [hlt]
    rw [hsym]
    have hfactor : ∀ i : Fin n,
        ∏ k ∈ Finset.univ.erase i, (u i - u k) = (n : ℂ) * (u i)⁻¹ := by
      intro i
      have himg : (Finset.univ.erase i).image u = (rootsFinset n).erase (u i) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨k, hki, rfl⟩; exact ⟨fun h => hki (hu_inj h), hu_mem k⟩
        · rintro ⟨hzu, hzr⟩
          rw [← hu_img, Finset.mem_image] at hzr
          rcases hzr with ⟨k, _, rfl⟩
          exact ⟨k, fun h => hzu (congrArg u h), rfl⟩
      rw [← prod_sub_other_roots (by omega) (hu_mem i), ← himg,
        Finset.prod_image fun _ _ _ _ h => hu_inj h]
    rw [Finset.prod_pow, Finset.prod_congr rfl fun i _ => hfactor i, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin, Finset.prod_inv_distrib, mul_pow, ← pow_mul, inv_pow]
    have hpsq : (∏ i : Fin n, u i) ^ 2 = 1 := by
      have hpimg : ∏ i : Fin n, u i = ∏ z ∈ Finset.univ.image u, z :=
        (Finset.prod_image (f := fun z : ℂ => z) fun _ _ _ _ h => hu_inj h).symm
      rw [hpimg, hu_img, prod_rootsFinset_sq (by omega)]
    rw [hpsq, inv_one, mul_one, mul_comm n 2]
  have hur_prod : ∏ k ∈ Finset.univ.erase r, (u r - u k) ^ 2 = ((n : ℂ) * (u r)⁻¹) ^ 2 := by
    rw [Finset.prod_pow]
    congr 1
    have himg : (Finset.univ.erase r).image u = (rootsFinset n).erase (u r) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨k, hkr, rfl⟩; exact ⟨fun h => hkr (hu_inj h), hu_mem k⟩
      · rintro ⟨hzu, hzr⟩
        rw [← hu_img, Finset.mem_image] at hzr
        rcases hzr with ⟨k, _, rfl⟩
        exact ⟨k, fun h => hzu (congrArg u h), rfl⟩
    rw [← prod_sub_other_roots (by omega) (hu_mem r), ← himg,
      Finset.prod_image (f := fun z : ℂ => u r - z) fun _ _ _ _ h => hu_inj h]
  rw [hur_prod] at hN_eval
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hurnz : u r ≠ 0 := mem_rootsFinset_ne_zero (by omega) (hu_mem r)
  rw [hpref, ← hchain_eq]
  apply mul_right_cancel₀ hchain_ne
  apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero hnne (inv_ne_zero hurnz)))
  calc (u r)⁻¹ ^ 2 * (∏ a : Fin (2 * n - 1), ∏ b : Fin (2 * n - 1),
          if a.1 + 2 ≤ b.1 then w b - w a else 1) * chain * ((n : ℂ) * (u r)⁻¹) ^ 2
      = (u r)⁻¹ ^ 2 * (((∏ a : Fin (2 * n - 1), ∏ b : Fin (2 * n - 1),
          if a.1 + 2 ≤ b.1 then w b - w a else 1) * chain) * ((n : ℂ) * (u r)⁻¹) ^ 2) := by ring
    _ = (u r)⁻¹ ^ 2 * (n : ℂ) ^ (2 * n) := by rw [hQ_mul, hN_eval]
    _ = (n : ℂ) ^ (2 * n - 2) * chain⁻¹ * chain * ((n : ℂ) * (u r)⁻¹) ^ 2 := by
        rw [mul_assoc ((n : ℂ) ^ (2 * n - 2)), inv_mul_cancel₀ hchain_ne, mul_one, mul_pow]
        have hpow : (n : ℂ) ^ (2 * n) = (n : ℂ) ^ (2 * n - 2) * (n : ℂ) ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring

private theorem root_average_const_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℂ)⁻¹) ^ (2 * n - 2) *
      ∑ ξ ∈ Fintype.piFinset (fun _ : Fin (2 * n - 2) => rootsFinset n),
        (let w : Fin (2 * n - 1) → ℂ := fun a =>
          if h : a.1 < 2 * n - 2 then ξ ⟨a.1, h⟩ else 1
        (∏ j : Fin (2 * n - 2), w ⟨j.1, by omega⟩ ^ 2) *
          ∏ a : Fin (2 * n - 1), ∏ b : Fin (2 * n - 1),
            if a.1 + 2 ≤ b.1 then w b - w a else 1) = 1 := by
  let m := 2 * n - 2
  let L := 2 * n - 1
  let extend : (Fin m → ℂ) → Fin L → ℂ := fun ξ a =>
    if h : a.1 < m then ξ ⟨a.1, h⟩ else 1
  let term : (Fin m → ℂ) → ℂ := fun ξ =>
    (∏ j : Fin m, extend ξ ⟨j.1, by omega⟩ ^ 2) *
      ∏ a : Fin L, ∏ b : Fin L, if a.1 + 2 ≤ b.1 then extend ξ b - extend ξ a else 1
  let S_good := (Fintype.piFinset fun _ : Fin m => rootsFinset n).filter fun ξ =>
    ∀ a b : Fin L, a.1 + 2 ≤ b.1 → extend ξ a ≠ extend ξ b
  have hrestrict : ∑ ξ ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n), term ξ =
      ∑ ξ ∈ S_good, term ξ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ξ hξ hng => ?_
    have hex : ∃ a b : Fin L, a.1 + 2 ≤ b.1 ∧ extend ξ a = extend ξ b := by
      by_contra hall
      apply hng
      refine Finset.mem_filter.mpr ⟨hξ, fun a b hab heq => hall ⟨a, b, hab, heq⟩⟩
    rcases hex with ⟨a, b, hab, heq⟩
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) ?_)
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    simp [hab, heq]
  change ((n : ℂ)⁻¹) ^ m * ∑ ξ ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n), term ξ = 1
  rw [hrestrict]
  let R1 : Finset ℂ := (rootsFinset n).erase 1
  have h1mem : (1 : ℂ) ∈ rootsFinset n := (mem_rootsFinset_iff (by omega) 1).mpr (one_pow n)
  have hR1_card : Fintype.card R1 = n - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem h1mem, rootsFinset_card (by omega)]
  let eR : Fin (n - 1) ≃ R1 := (Fintype.equivFinOfCardEq hR1_card).symm
  let v : Fin (n - 1) → ℂ := fun i => (eR i).1
  have hv_inj : Function.Injective v := fun i j h => eR.injective (Subtype.ext h)
  have hv_ne1 : ∀ i, v i ≠ 1 := fun i => (Finset.mem_erase.mp (eR i).2).1
  have hv_mem : ∀ i, v i ∈ rootsFinset n := fun i => Finset.mem_of_mem_erase (eR i).2
  let uOf : Equiv.Perm (Fin (n - 1)) → Fin n → ℂ := fun π i =>
    if h : i.1 < n - 1 then v (π ⟨i.1, h⟩) else 1
  have huOf_inj : ∀ π, Function.Injective (uOf π) := by
    intro π i j h
    by_cases hi : i.1 < n - 1 <;> by_cases hj : j.1 < n - 1
    · simp only [uOf, dif_pos hi, dif_pos hj] at h
      exact Fin.ext (by simpa using congrArg Fin.val (π.injective (hv_inj h)))
    · simp only [uOf, dif_pos hi, dif_neg hj] at h
      exact (hv_ne1 _ h).elim
    · simp only [uOf, dif_neg hi, dif_pos hj] at h
      exact (hv_ne1 _ h.symm).elim
    · exact Fin.ext (by have := i.2; have := j.2; omega)
  have huOf_mem : ∀ π i, uOf π i ∈ rootsFinset n := by
    intro π i
    by_cases hi : i.1 < n - 1
    · simp only [uOf, dif_pos hi]; exact hv_mem _
    · simp only [uOf, dif_neg hi]; exact h1mem
  have huOf_last : ∀ π, uOf π ⟨n - 1, by omega⟩ = 1 := fun π => by simp [uOf]
  let mkXi : Fin n × Equiv.Perm (Fin (n - 1)) → Fin m → ℂ := fun p j =>
    uOf p.2 (blockIdx p.1 ⟨j.1, by omega⟩)
  have hext_mk : ∀ p (a : Fin L), extend (mkXi p) a = uOf p.2 (blockIdx p.1 a) := by
    intro p a
    by_cases ha : a.1 < m
    · simp [extend, ha, mkXi]
    · have hal : a.1 < 2 * n - 1 := a.2
      have ham : ¬ a.1 < 2 * n - 2 := ha
      have haeq : a = ⟨2 * n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [haeq]
      simp [extend, m, blockIdx_last hn p.1, huOf_last p.2]
  have hbij : ∑ ξ ∈ S_good, term ξ =
      ∑ p : Fin n × Equiv.Perm (Fin (n - 1)),
        ((n : ℂ) ^ m) *
          (chainDen 1 (List.ofFn fun i : Fin (n - 1) => v (p.2 i)))⁻¹ := by
    symm
    refine Finset.sum_bij (fun p _ => mkXi p) ?_ ?_ ?_ ?_
    · intro p _
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => huOf_mem p.2 _, ?_⟩
      intro a b hab heq
      rw [hext_mk, hext_mk] at heq
      have hle := blockIdx_eq_imp_adj p.1 (by omega) (huOf_inj p.2 heq)
      omega
    · rintro ⟨r₁, π₁⟩ _ ⟨r₂, π₂⟩ _ heq
      have hwall : ∀ a : Fin L, uOf π₁ (blockIdx r₁ a) = uOf π₂ (blockIdx r₂ a) := by
        intro a
        rw [← hext_mk (r₁, π₁) a, ← hext_mk (r₂, π₂) a, heq]
      have hcard_eq : ∀ i : Fin n,
          (Finset.univ.filter fun a : Fin L => uOf π₁ (blockIdx r₁ a) = uOf π₁ i).card =
          if i = r₁ then 1 else 2 := by
        intro i
        have hf : (Finset.univ.filter fun a : Fin L => uOf π₁ (blockIdx r₁ a) = uOf π₁ i) =
            Finset.univ.filter fun a : Fin L => blockIdx r₁ a = i := by
          ext a; simp [(huOf_inj π₁).eq_iff]
        rw [hf, blockIdx_fiber_card]
      have hr : r₁ = r₂ := by
        have h1 := hcard_eq r₁
        rw [if_pos rfl] at h1
        have hmem1 : uOf π₁ r₁ ∈ rootsFinset n := huOf_mem π₁ r₁
        have hex2 : ∃ i₂ : Fin n, uOf π₂ i₂ = uOf π₁ r₁ := by
          by_cases h1u : uOf π₁ r₁ = 1
          · exact ⟨⟨n - 1, by omega⟩, by rw [h1u, huOf_last]⟩
          · let s : R1 := ⟨uOf π₁ r₁, Finset.mem_erase.mpr ⟨h1u, hmem1⟩⟩
            let j := π₂⁻¹ (eR.symm s)
            refine ⟨⟨j.1, by omega⟩, ?_⟩
            simp [uOf, j, v, s]
        rcases hex2 with ⟨i₂, hi₂⟩
        have h2 : (Finset.univ.filter fun a : Fin L => uOf π₂ (blockIdx r₂ a) = uOf π₂ i₂).card =
            if i₂ = r₂ then 1 else 2 := by
          have hf : (Finset.univ.filter fun a : Fin L => uOf π₂ (blockIdx r₂ a) = uOf π₂ i₂) =
              Finset.univ.filter fun a : Fin L => blockIdx r₂ a = i₂ := by
            ext a; simp [(huOf_inj π₂).eq_iff]
          rw [hf, blockIdx_fiber_card]
        simp_rw [← hwall, hi₂] at h2
        rw [h1] at h2
        have hi2r : i₂ = r₂ := by by_contra h; simp [h] at h2
        rw [hi2r] at hi₂
        by_contra hrne
        have hrnv : r₁.1 ≠ r₂.1 := fun h => hrne (Fin.ext h)
        rcases lt_or_gt_of_ne hrnv with hlt | hgt
        · let a₁ : Fin L := ⟨2 * r₁.1, by have := r₂.2; omega⟩
          let a₂ : Fin L := ⟨2 * r₁.1 + 1, by have := r₂.2; omega⟩
          have hb2 : blockIdx r₂ a₁ = blockIdx r₂ a₂ := by
            ext; simp only [blockIdx, blockIdxVal, a₁, a₂]; split_ifs <;> omega
          have he12 : uOf π₁ (blockIdx r₁ a₁) = uOf π₁ (blockIdx r₁ a₂) := by
            rw [hwall a₁, hwall a₂, hb2]
          have hba := huOf_inj π₁ he12
          have hv1 : (blockIdx r₁ a₁).1 = r₁.1 := by
            simp only [blockIdx, blockIdxVal, a₁]; split_ifs <;> omega
          have hv2 : (blockIdx r₁ a₂).1 = r₁.1 + 1 := by
            have := r₁.2; simp only [blockIdx, blockIdxVal, a₂]; split_ifs <;> omega
          omega
        · let a₁ : Fin L := ⟨2 * r₂.1, by have := r₁.2; omega⟩
          let a₂ : Fin L := ⟨2 * r₂.1 + 1, by have := r₁.2; omega⟩
          have hb1 : blockIdx r₁ a₁ = blockIdx r₁ a₂ := by
            ext; simp only [blockIdx, blockIdxVal, a₁, a₂]; split_ifs <;> omega
          have he12 : uOf π₂ (blockIdx r₂ a₁) = uOf π₂ (blockIdx r₂ a₂) := by
            rw [← hwall a₁, ← hwall a₂, hb1]
          have hba := huOf_inj π₂ he12
          have hv1 : (blockIdx r₂ a₁).1 = r₂.1 := by
            simp only [blockIdx, blockIdxVal, a₁]; split_ifs <;> omega
          have hv2 : (blockIdx r₂ a₂).1 = r₂.1 + 1 := by
            have := r₂.2; simp only [blockIdx, blockIdxVal, a₂]; split_ifs <;> omega
          omega
      subst hr
      congr 1
      ext i
      have hil : i.1 < n - 1 := i.2
      let a : Fin L := if i.1 ≤ r₁.1 then ⟨2 * i.1, by omega⟩ else ⟨2 * i.1 - 1, by omega⟩
      have hba : blockIdx r₁ a = ⟨i.1, by omega⟩ := by
        ext
        by_cases hi : i.1 ≤ r₁.1
        · simp only [a, if_pos hi, blockIdx, blockIdxVal]; split_ifs <;> omega
        · simp only [a, if_neg hi, blockIdx, blockIdxVal]; split_ifs <;> omega
      have h := hwall a
      rw [hba] at h
      simp only [uOf, dif_pos i.2] at h
      exact congrArg Fin.val (hv_inj h)
    · intro ξ hξ
      rcases Finset.mem_filter.mp hξ with ⟨hξpi, hξnadj⟩
      have hmem : ∀ a : Fin L, extend ξ a ∈ rootsFinset n := by
        intro a
        by_cases ha : a.1 < m
        · simp only [extend, dif_pos ha]; exact Fintype.mem_piFinset.mp hξpi ⟨a.1, ha⟩
        · simp only [extend, dif_neg ha]; exact h1mem
      have hlast : extend ξ ⟨2 * n - 2, by omega⟩ = 1 := by simp [extend, m]
      rcases nonadj_tiling_classification hn (extend ξ) hmem hlast hξnadj with
        ⟨r, u, hu_inj, hu_mem, hu_last, hwu⟩
      let g : Fin (n - 1) → Fin (n - 1) := fun i =>
        eR.symm ⟨u ⟨i.1, by omega⟩, Finset.mem_erase.mpr
          ⟨fun h1 => by
            have := congrArg Fin.val (hu_inj (h1.trans hu_last.symm))
            dsimp at this; have := i.2; omega,
           hu_mem _⟩⟩
      have hginj : Function.Injective g := fun i j h => by
        have hv' := congrArg Subtype.val (eR.symm.injective h)
        exact Fin.ext (by simpa using congrArg Fin.val (hu_inj hv'))
      let π : Equiv.Perm (Fin (n - 1)) :=
        Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hginj)
      have hu_eq : uOf π = u := by
        ext i
        by_cases hi : i.1 < n - 1
        · simp only [uOf, dif_pos hi]
          change (eR (g ⟨i.1, hi⟩)).1 = u i
          simp [g]
        · have hil : i.1 < n := i.2
          have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hieq]
          simp [uOf, hu_last]
      refine ⟨(r, π), Finset.mem_univ _, ?_⟩
      ext j
      change uOf π (blockIdx r ⟨j.1, by omega⟩) = ξ j
      rw [hu_eq, ← hwu ⟨j.1, by omega⟩]
      simp [extend, j.2]
    · rintro ⟨r, π⟩ _
      have heval := block_nonadj_prod_eval hn r (uOf π) (huOf_inj π) (huOf_mem π) (huOf_last π)
      have hlist : (fun i : Fin (n - 1) => uOf π ⟨i.1, by omega⟩) = fun i => v (π i) := by
        ext i; simp [uOf, i.2]
      rw [hlist] at heval
      dsimp only [term]
      simp_rw [hext_mk (r, π)]
      exact heval.symm
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_perm_chainDen_inv 1 v hv_inj hv_ne1]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hprod_v : ∏ i : Fin (n - 1), (1 - v i)⁻¹ = ((n : ℂ))⁻¹ := by
    rw [Finset.prod_inv_distrib]
    congr 1
    have himg : Finset.univ.image v = R1 := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, v]
      constructor
      · rintro ⟨i, rfl⟩; exact (eR i).2
      · intro hz; exact ⟨eR.symm ⟨z, hz⟩, by simp⟩
    dsimp only [R1] at himg
    rw [← prod_one_sub_roots (by omega), ← himg,
      Finset.prod_image (f := fun z => 1 - z) fun _ _ _ _ h => hv_inj h]
  rw [hprod_v]
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero m hnne),
    one_mul, mul_inv_cancel₀ hnne]

private theorem root_average_degree_pinch {n : ℕ} (hn : 2 ≤ n)
    (S : Fin (2 * n - 2) → ℂ) :
    let m := 2 * n - 2
    let L := 2 * n - 1
    let wOf : (Fin m → ℂ) → (Fin m → ℂ) → Fin L → ℂ := fun sc ξ a =>
      if h : a.1 < m then ξ ⟨a.1, h⟩ * sc ⟨a.1, h⟩ else 1
    ((n : ℂ)⁻¹) ^ m *
      ∑ ξ ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n),
        ((∏ j : Fin m, wOf S ξ ⟨j.1, by omega⟩ ^ 2) *
          ∏ a : Fin L, ∏ b : Fin L, if a.1 + 2 ≤ b.1 then wOf S ξ b - wOf S ξ a else 1) =
    (∏ j : Fin m, S j ^ n) := by
  intro m L wOf
  let P : Finset (Fin L × Fin L) := Finset.univ.filter fun p => p.1.1 + 2 ≤ p.2.1
  let degA : Finset (Fin L × Fin L) → Fin m → ℕ := fun A j =>
    2 + (A.filter fun p => p.2.1 = j.1).card + ((P \ A).filter fun p => p.1.1 = j.1).card
  have hdeg_bounds : ∀ A ∈ P.powerset, ∀ j : Fin m, 2 ≤ degA A j ∧ degA A j < 2 * n := by
    intro A hA j
    have hsub : A ⊆ P := Finset.mem_powerset.mp hA
    refine ⟨by dsimp [degA]; omega, ?_⟩
    let bad : Finset (Fin L) :=
      Finset.univ.filter fun c : Fin L => c.1 ≠ j.1 ∧ c.1 ≠ j.1 + 1
    have hbad_card : bad.card = L - 2 := by
      let c₁ : Fin L := ⟨j.1, by have := j.2; omega⟩
      let c₂ : Fin L := ⟨j.1 + 1, by have := j.2; omega⟩
      have hne : c₂ ≠ c₁ := fun h => by have := congrArg Fin.val h; dsimp [c₁, c₂] at this; omega
      have hbeq : bad = (Finset.univ.erase c₁).erase c₂ := by
        ext c
        simp only [bad, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
          and_true, c₁, c₂]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h2 (congrArg Fin.val h), fun h => h1 (congrArg Fin.val h)⟩
        · rintro ⟨h2, h1⟩; exact ⟨fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h)⟩
      rw [hbeq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ c₁), Finset.card_fin]
      omega
    let B₁ : Finset (Fin L) := (A.filter fun p => p.2.1 = j.1).image Prod.fst
    let B₂ : Finset (Fin L) := ((P \ A).filter fun p => p.1.1 = j.1).image Prod.snd
    have hc1 : B₁.card = (A.filter fun p => p.2.1 = j.1).card :=
      Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h =>
        Prod.ext h (Fin.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
    have hc2 : B₂.card = ((P \ A).filter fun p => p.1.1 = j.1).card :=
      Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h =>
        Prod.ext (Fin.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)) h
    have hdisj : Disjoint B₁ B₂ := by
      refine Finset.disjoint_left.mpr fun c hc1' hc2' => ?_
      rcases Finset.mem_image.mp hc1' with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hc2' with ⟨p₂, hp₂, heq⟩
      have h1 : p₁.1.1 + 2 ≤ j.1 := by
        have := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mp hp₁).1)).2
        have := (Finset.mem_filter.mp hp₁).2
        omega
      have h2 : j.1 + 2 ≤ p₂.2.1 := by
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₂).1).1).2
        have := (Finset.mem_filter.mp hp₂).2
        omega
      have hv := congrArg Fin.val heq
      omega
    have hsub_bad : B₁ ∪ B₂ ⊆ bad := by
      intro c hc
      rcases Finset.mem_union.mp hc with hc1' | hc2'
      · rcases Finset.mem_image.mp hc1' with ⟨p₁, hp₁, rfl⟩
        have := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mp hp₁).1)).2
        have := (Finset.mem_filter.mp hp₁).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      · rcases Finset.mem_image.mp hc2' with ⟨p₂, hp₂, rfl⟩
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₂).1).1).2
        have := (Finset.mem_filter.mp hp₂).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    have hle := Finset.card_le_card hsub_bad
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2, hbad_card] at hle
    dsimp only [degA, L] at hle ⊢
    omega
  have hexpand : ∀ (sc ξ : Fin m → ℂ),
      (∏ j : Fin m, wOf sc ξ ⟨j.1, by omega⟩ ^ 2) *
        (∏ a : Fin L, ∏ b : Fin L, if a.1 + 2 ≤ b.1 then wOf sc ξ b - wOf sc ξ a else 1) =
      ∑ A ∈ P.powerset, (-1 : ℂ) ^ (P \ A).card *
        (∏ j : Fin m, sc j ^ degA A j) * (∏ j : Fin m, ξ j ^ degA A j) := by
    intro sc ξ
    have hp : (∏ a : Fin L, ∏ b : Fin L, if a.1 + 2 ≤ b.1 then wOf sc ξ b - wOf sc ξ a else 1) =
        ∏ p ∈ P, (wOf sc ξ p.2 - wOf sc ξ p.1) := by
      rw [← Fintype.prod_prod_type', ← Finset.prod_filter]
    have hsub_prod : ∏ p ∈ P, (wOf sc ξ p.2 - wOf sc ξ p.1) =
        ∑ A ∈ P.powerset, (∏ p ∈ A, wOf sc ξ p.2) * (∏ p ∈ P \ A, (-wOf sc ξ p.1)) := by
      simp_rw [sub_eq_add_neg]
      exact Finset.prod_add _ _ _
    rw [hp, hsub_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hm_pos : 0 < m := by omega
    have hfactor_w : ∀ (T : Finset (Fin L × Fin L)) (sel : Fin L × Fin L → Fin L),
        ∏ p ∈ T, wOf sc ξ (sel p) =
        ∏ j : Fin m, (ξ j * sc j) ^ (T.filter fun p => (sel p).1 = j.1).card := by
      intro T sel
      have hfil : ∏ p ∈ T, wOf sc ξ (sel p) =
          ∏ p ∈ T.filter (fun p => (sel p).1 < m), wOf sc ξ (sel p) := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
        have hnl : ¬ (sel p).1 < m := fun h => hnp (Finset.mem_filter.mpr ⟨hp, h⟩)
        simp [wOf, hnl]
      let selFin : Fin L × Fin L → Fin m := fun p =>
        if h : (sel p).1 < m then ⟨(sel p).1, h⟩ else ⟨0, hm_pos⟩
      rw [hfil, ← Finset.prod_fiberwise_of_maps_to (g := selFin)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hfeq : (T.filter fun p => (sel p).1 < m).filter (fun p => selFin p = j) =
          T.filter (fun p => (sel p).1 = j.1) := by
        ext p
        simp only [Finset.mem_filter, Fin.ext_iff, selFin]
        constructor
        · rintro ⟨⟨hp, hlt⟩, he⟩; simp only [dif_pos hlt] at he; exact ⟨hp, he⟩
        · rintro ⟨hp, he⟩
          have hlt : (sel p).1 < m := by rw [he]; exact j.2
          exact ⟨⟨hp, hlt⟩, by simp only [dif_pos hlt]; exact he⟩
      rw [hfeq]
      have hcongr : ∀ p ∈ T.filter (fun p => (sel p).1 = j.1),
          wOf sc ξ (sel p) = ξ j * sc j := by
        intro p hp
        have he := (Finset.mem_filter.mp hp).2
        have hlt : (sel p).1 < m := by rw [he]; exact j.2
        have hfj : (⟨(sel p).1, hlt⟩ : Fin m) = j := Fin.ext he
        simp [wOf, hlt, hfj]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    have hneg : ∏ p ∈ P \ A, (-wOf sc ξ p.1) =
        (-1 : ℂ) ^ (P \ A).card * ∏ p ∈ P \ A, wOf sc ξ p.1 := by
      have : ∀ p ∈ P \ A, -wOf sc ξ p.1 = (-1 : ℂ) * wOf sc ξ p.1 := fun _ _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    have h0 : ∏ j : Fin m, wOf sc ξ ⟨j.1, by omega⟩ ^ 2 = ∏ j : Fin m, (ξ j * sc j) ^ 2 :=
      Finset.prod_congr rfl fun j _ => by simp [wOf, j.2]
    rw [h0, hneg, hfactor_w A Prod.snd, hfactor_w (P \ A) Prod.fst]
    have hcomb : (∏ j : Fin m, (ξ j * sc j) ^ 2) *
        (∏ j : Fin m, (ξ j * sc j) ^ (A.filter fun p => p.2.1 = j.1).card) *
        (∏ j : Fin m, (ξ j * sc j) ^ ((P \ A).filter fun p => p.1.1 = j.1).card) =
        (∏ j : Fin m, sc j ^ degA A j) * (∏ j : Fin m, ξ j ^ degA A j) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [degA, pow_add, mul_pow]
      ring
    calc (∏ j : Fin m, (ξ j * sc j) ^ 2) *
          ((∏ j : Fin m, (ξ j * sc j) ^ (A.filter fun p => p.2.1 = j.1).card) *
          ((-1 : ℂ) ^ (P \ A).card *
            ∏ j : Fin m, (ξ j * sc j) ^ ((P \ A).filter fun p => p.1.1 = j.1).card))
        = (-1 : ℂ) ^ (P \ A).card * ((∏ j : Fin m, (ξ j * sc j) ^ 2) *
          (∏ j : Fin m, (ξ j * sc j) ^ (A.filter fun p => p.2.1 = j.1).card) *
          (∏ j : Fin m, (ξ j * sc j) ^ ((P \ A).filter fun p => p.1.1 = j.1).card)) := by ring
      _ = _ := by rw [hcomb, mul_assoc]
  have havg : ∀ sc : Fin m → ℂ,
      ((n : ℂ)⁻¹) ^ m *
        ∑ ξ ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n),
          ((∏ j : Fin m, wOf sc ξ ⟨j.1, by omega⟩ ^ 2) *
            ∏ a : Fin L, ∏ b : Fin L, if a.1 + 2 ≤ b.1 then wOf sc ξ b - wOf sc ξ a else 1) =
      (∑ A ∈ P.powerset.filter (fun A => ∀ j : Fin m, degA A j = n),
        (-1 : ℂ) ^ (P \ A).card) * (∏ j : Fin m, sc j ^ n) := by
    intro sc
    simp_rw [hexpand sc]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ A ∈ P.powerset,
        ((n : ℂ)⁻¹) ^ m *
          (∑ ξ ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n),
            (-1 : ℂ) ^ (P \ A).card * (∏ j : Fin m, sc j ^ degA A j) *
              (∏ j : Fin m, ξ j ^ degA A j)) =
        if ∀ j : Fin m, degA A j = n then
          (-1 : ℂ) ^ (P \ A).card * ∏ j : Fin m, sc j ^ n
        else 0 := by
      intro A hA
      rw [← Finset.mul_sum,
        Finset.sum_prod_piFinset (rootsFinset n) (fun j z => z ^ degA A j)]
      have hn1 : 1 ≤ n := by omega
      simp_rw [sum_rootsFinset_pow hn1]
      have hdvd_iff : ∀ j : Fin m, (n ∣ degA A j) ↔ degA A j = n := by
        intro j
        rcases hdeg_bounds A hA j with ⟨hge, hlt⟩
        constructor
        · rintro ⟨q, hq⟩
          have hq1 : q = 1 := by
            by_cases hq0 : q = 0
            · subst hq0; omega
            · by_cases hq2 : 2 ≤ q
              · have : n * 2 ≤ n * q := Nat.mul_le_mul_left n hq2
                omega
              · omega
          subst hq1; omega
        · intro he; rw [he]
      simp_rw [hdvd_iff]
      by_cases hall : ∀ j : Fin m, degA A j = n
      · rw [if_pos hall]
        have hp1 : ∏ j : Fin m, (if degA A j = n then (n : ℂ) else 0) = (n : ℂ) ^ m := by
          simp [hall]
        have hp2 : ∏ j : Fin m, sc j ^ degA A j = ∏ j : Fin m, sc j ^ n :=
          Finset.prod_congr rfl fun j _ => by rw [hall j]
        have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hp1, hp2, inv_pow]
        field_simp
      · rw [if_neg hall]
        have hex : ∃ j : Fin m, degA A j ≠ n := by
          by_contra h; exact hall fun j => by by_contra hj; exact h ⟨j, hj⟩
        rcases hex with ⟨j, hj⟩
        have h0p : ∏ i : Fin m, (if degA A i = n then (n : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
        rw [h0p, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  rw [havg S]
  have h1 := havg (fun _ => 1)
  have h1_rhs : (∏ j : Fin m, (1 : ℂ) ^ n) = 1 := by simp
  rw [h1_rhs, mul_one] at h1
  have h1_val : ((n : ℂ)⁻¹) ^ m *
      ∑ ξ ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n),
        ((∏ j : Fin m, wOf (fun _ => 1) ξ ⟨j.1, by omega⟩ ^ 2) *
          ∏ a : Fin L, ∏ b : Fin L,
            if a.1 + 2 ≤ b.1 then wOf (fun _ => 1) ξ b - wOf (fun _ => 1) ξ a else 1) = 1 := by
    have hw1 : ∀ ξ a, wOf (fun _ => 1) ξ a = if h : a.1 < m then ξ ⟨a.1, h⟩ else 1 := by
      intro ξ a; by_cases h : a.1 < m <;> simp [wOf, h]
    simp_rw [hw1]
    exact root_average_const_eq_one hn
  rw [← h1, h1_val, one_mul]

/-- **Master quotient-polynomial factorization**: for every `n ≥ 1`, the signed prefix-sum quotient
polynomial over `S_{2n-1}` factors completely as
`∑_{τ ∈ S_{2n-1}} sign(τ) ∏_{k=1}^{2n-2} X_k^{⌊S_k(τ) / n⌋} = ∏_{k=1}^{2n-2} (X_k^k - X_k^{k-1})`.
-/
theorem quotientPoly_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    quotientPoly n =
      ∏ k : Fin (2 * n - 2), (MvPolynomial.X k ^ (k.1 + 1) - MvPolynomial.X k ^ k.1) := by
  by_cases hn1 : n = 1
  · subst hn1
    change quotientPoly 1 = ∏ k : Fin 0, (MvPolynomial.X k ^ (k.1 + 1) - MvPolynomial.X k ^ k.1)
    simp [quotientPoly]
  have hn2 : 2 ≤ n := by omega
  let m := 2 * n - 2
  let L := 2 * n - 1
  apply MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  let dom : Set ℂ := Set.range fun r : ℕ => ((r + 2 : ℕ) : ℂ) ^ n
  have hdom_inf : dom.Infinite := by
    refine Set.infinite_range_of_injective fun r₁ r₂ h => ?_
    have hnat : (r₁ + 2) ^ n = (r₂ + 2) ^ n := by exact_mod_cast h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Nat.pow_lt_pow_left (by omega : r₁ + 2 < r₂ + 2) (by omega)).ne hnat
    · exact (Nat.pow_lt_pow_left (by omega : r₂ + 2 < r₁ + 2) (by omega)).ne' hnat
  refine MvPolynomial.funext_set (fun _ => dom) (fun _ => hdom_inf) fun x hx => ?_
  have hxmem : ∀ k : Fin m, ∃ r : ℕ, ((r + 2 : ℕ) : ℂ) ^ n = x k :=
    fun k => hx k (Set.mem_univ k)
  choose r hr using hxmem
  let s : Fin m → ℂ := fun k => ((r k + 2 : ℕ) : ℂ)
  have hs_pow : ∀ k, s k ^ n = x k := hr
  have hs_ne : ∀ k, s k ≠ 0 := fun k => Nat.cast_ne_zero.mpr (by omega)
  have hs_ne1 : ∀ k, ∀ z ∈ rootsFinset n, z * s k ≠ 1 := by
    intro k z hz heq
    have hpow := congrArg (· ^ n) heq
    rw [mul_pow, (mem_rootsFinset_iff hn z).mp hz, one_mul, one_pow] at hpow
    dsimp only [s] at hpow
    have hnat : (r k + 2) ^ n = 1 := by exact_mod_cast hpow
    have hgt : 1 < (r k + 2) ^ n := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hx_ne : ∀ k, x k ≠ 0 := fun k => by rw [← hs_pow k]; exact pow_ne_zero n (hs_ne k)
  simp only [quotientPoly, MvPolynomial.eval_map, map_sum, map_mul, map_prod, map_pow,
    map_sub, MvPolynomial.eval₂_X, eq_intCast, map_intCast]
  change ∑ τ : Equiv.Perm (Fin L), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      ∏ k : Fin m, x k ^ (permPrefixSum L τ (k.1 + 1) / n) =
    ∏ k : Fin m, (x k ^ (k.1 + 1) - x k ^ k.1)
  have hfilter_tau : ∀ τ : Equiv.Perm (Fin L),
      ∏ k : Fin m, x k ^ (permPrefixSum L τ (k.1 + 1) / n) =
      ((n : ℂ)⁻¹) ^ m *
        ∑ z ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n),
          (∏ k : Fin m, (z k * s k) ^ permPrefixSum L τ (k.1 + 1)) *
          (∏ k : Fin m, ((1 - (x k)⁻¹) / (1 - (z k * s k)⁻¹))) := by
    intro τ
    have hk : ∀ k : Fin m, x k ^ (permPrefixSum L τ (k.1 + 1) / n) =
        ((n : ℂ)⁻¹) * ∑ z ∈ rootsFinset n,
          (z * s k) ^ permPrefixSum L τ (k.1 + 1) * ((1 - (x k)⁻¹) / (1 - (z * s k)⁻¹)) := by
      intro k
      rw [← hs_pow k]
      exact (root_quotient_filter hn (hs_ne k) (hs_ne1 k) _).symm
    simp_rw [hk]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_univ_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib
  simp_rw [hfilter_tau, ← mul_assoc, mul_comm ((Equiv.Perm.sign _ : ℤ) : ℂ) (((n : ℂ)⁻¹) ^ m),
    mul_assoc]
  rw [← Finset.mul_sum]
  conv_lhs =>
    arg 2
    rw [Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _, Finset.sum_comm]
  let S : Fin m → ℂ := fun j => ∏ k : Fin m, if j.1 ≤ k.1 then s k else 1
  let xiOf : (Fin m → ℂ) → Fin m → ℂ := fun z j => ∏ k : Fin m, if j.1 ≤ k.1 then z k else 1
  let wOf : (Fin m → ℂ) → Fin L → ℂ := fun ξ a =>
    if h : a.1 < m then ξ ⟨a.1, h⟩ * S ⟨a.1, h⟩ else 1
  have hw_rec : ∀ z (k : Fin m),
      wOf (xiOf z) ⟨k.1, by omega⟩ = (z k * s k) * wOf (xiOf z) ⟨k.1 + 1, by omega⟩ := by
    intro z k
    have hprod_rec : ∀ (f : Fin m → ℂ),
        (∏ i : Fin m, if k.1 ≤ i.1 then f i else 1) =
        f k * (if hk : k.1 + 1 < m then ∏ i : Fin m, if k.1 + 1 ≤ i.1 then f i else 1 else 1) := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m => if k.1 ≤ i.1 then f i else 1)
        (Finset.mem_univ k), if_pos le_rfl]
      congr 1
      by_cases hk : k.1 + 1 < m
      · rw [dif_pos hk, ← Finset.mul_prod_erase Finset.univ
          (fun i : Fin m => if k.1 + 1 ≤ i.1 then f i else 1) (Finset.mem_univ k),
          if_neg (by omega), one_mul]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i.1 ≠ k.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hiff : (k.1 ≤ i.1) ↔ (k.1 + 1 ≤ i.1) := by omega
        simp [hiff]
      · rw [dif_neg hk]
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i.1 ≠ k.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have := i.2
        exact if_neg (by omega)
    simp only [wOf, dif_pos k.2, xiOf, S]
    rw [hprod_rec z, hprod_rec s]
    by_cases hk : k.1 + 1 < m
    · simp only [dif_pos hk]; ring
    · simp only [dif_neg hk]; ring
  have hvand_cancel : ∀ z ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n),
      ∑ τ : Equiv.Perm (Fin L), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ((∏ k : Fin m, (z k * s k) ^ permPrefixSum L τ (k.1 + 1)) *
         (∏ k : Fin m, ((1 - (x k)⁻¹) / (1 - (z k * s k)⁻¹)))) =
      (∏ k : Fin m, ((x k)⁻¹ - 1)) *
        ((∏ j : Fin m, wOf (xiOf z) ⟨j.1, by omega⟩ ^ 2) *
          ∏ a : Fin L, ∏ b : Fin L,
            if a.1 + 2 ≤ b.1 then wOf (xiOf z) b - wOf (xiOf z) a else 1) := by
    intro z hz
    have hzm : ∀ k, z k ∈ rootsFinset n := fun k => Fintype.mem_piFinset.mp hz k
    let w := wOf (xiOf z)
    have hw_ne : ∀ a : Fin L, w a ≠ 0 := by
      intro a
      by_cases ha : a.1 < m
      · simp only [w, wOf, dif_pos ha, xiOf, S]
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
          (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
        · split_ifs <;> [exact mem_rootsFinset_ne_zero hn (hzm k); exact one_ne_zero]
        · split_ifs <;> [exact hs_ne k; exact one_ne_zero]
      · simp [w, wOf, ha]
    have hpow_reidx : ∀ τ : Equiv.Perm (Fin L),
        ∏ k : Fin m, (z k * s k) ^ permPrefixSum L τ (k.1 + 1) =
        (∏ j : Fin m, w ⟨j.1, by omega⟩) * ∏ a : Fin L, w a ^ (τ a).1 := by
      intro τ
      have hlhs : ∏ k : Fin m, (z k * s k) ^ permPrefixSum L τ (k.1 + 1) =
          ∏ a : Fin L, w a ^ ((τ a).1 + 1) := by
        simp only [permPrefixSum, ← Finset.prod_pow_eq_pow_sum]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun a _ => ?_
        have hwa : w a = ∏ k : Fin m, if a.1 < k.1 + 1 then z k * s k else 1 := by
          by_cases ha : a.1 < m
          · simp only [w, wOf, dif_pos ha, xiOf, S, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => ?_
            by_cases hle : a.1 ≤ k.1
            · have hlt : a.1 < k.1 + 1 := by omega
              simp [hle, hlt]
            · have hnlt : ¬ a.1 < k.1 + 1 := by omega
              simp [hle, hnlt]
          · simp only [w, wOf, dif_neg ha]
            symm
            exact Finset.prod_eq_one fun k _ => if_neg (by have := k.2; omega)
        rw [hwa, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hlt : a.1 < k.1 + 1 <;> simp [hlt]
      rw [hlhs]
      simp_rw [pow_succ']
      rw [Finset.prod_mul_distrib]
      congr 1
      have heq : L = m + 1 := by omega
      let e : Fin (m + 1) ≃ Fin L := finCongr heq.symm
      rw [← Equiv.prod_comp e w, Fin.prod_univ_castSucc]
      have hl : w (e (Fin.last m)) = 1 := by simp [w, wOf, e]
      rw [hl, mul_one]
      rfl
    have hsum_tau :
        ∑ τ : Equiv.Perm (Fin L), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ((∏ k : Fin m, (z k * s k) ^ permPrefixSum L τ (k.1 + 1)) *
           (∏ k : Fin m, ((1 - (x k)⁻¹) / (1 - (z k * s k)⁻¹)))) =
        (∏ j : Fin m, w ⟨j.1, by omega⟩) *
          (∏ a : Fin L, ∏ b ∈ Finset.Ioi a, (w b - w a)) *
          (∏ k : Fin m, ((1 - (x k)⁻¹) / (1 - (z k * s k)⁻¹))) := by
      simp_rw [hpow_reidx]
      have hvand : ∑ τ : Equiv.Perm (Fin L),
          ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ a : Fin L, w a ^ (τ a).1 =
          ∏ a : Fin L, ∏ b ∈ Finset.Ioi a, (w b - w a) := by
        rw [← Matrix.det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs' | hs' <;>
          simp [hs', Matrix.vandermonde]
      rw [← hvand, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [hsum_tau]
    have hvsplit : ∏ a : Fin L, ∏ b ∈ Finset.Ioi a, (w b - w a) =
        (∏ k : Fin m, (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩)) *
        (∏ a : Fin L, ∏ b : Fin L, if a.1 + 2 ≤ b.1 then w b - w a else 1) := by
      have hall : ∏ a : Fin L, ∏ b ∈ Finset.Ioi a, (w b - w a) =
          ∏ a : Fin L, ∏ b : Fin L, if a.1 < b.1 then w b - w a else 1 :=
        Finset.prod_congr rfl fun a _ => by
          rw [← Finset.prod_filter]
          exact Finset.prod_congr
            (by ext b; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ,
              true_and]; rfl)
            fun _ _ => rfl
      have hadj : ∏ k : Fin m, (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) =
          ∏ a : Fin L, ∏ b : Fin L, if b.1 = a.1 + 1 then w b - w a else 1 := by
        rw [← Fintype.prod_prod_type', ← Finset.prod_filter]
        refine Finset.prod_bij (fun k _ => (⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩))
          ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (fun p => p.1.1) h)
        · intro p hp
          have he : p.2.1 = p.1.1 + 1 := (Finset.mem_filter.mp hp).2
          have := p.2.2
          exact ⟨⟨p.1.1, by omega⟩, Finset.mem_univ _, Prod.ext rfl (Fin.ext he.symm)⟩
        · intro _ _; rfl
      rw [hall, hadj, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b _ => ?_
      by_cases h1 : b.1 = a.1 + 1
      · simp [h1]
      · by_cases h2 : a.1 + 2 ≤ b.1
        · have hlt : a.1 < b.1 := by omega
          simp [h1, h2, hlt]
        · have hnlt : ¬ a.1 < b.1 := by omega
          simp [h1, h2, hnlt]
    have hcancel :
        (∏ k : Fin m, (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩)) *
          (∏ k : Fin m, ((1 - (x k)⁻¹) / (1 - (z k * s k)⁻¹))) =
        (∏ k : Fin m, ((x k)⁻¹ - 1)) * (∏ j : Fin m, w ⟨j.1, by omega⟩) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hrec : w ⟨k.1, by omega⟩ = (z k * s k) * w ⟨k.1 + 1, by omega⟩ := hw_rec z k
      have hu : z k * s k ≠ 0 := mul_ne_zero (mem_rootsFinset_ne_zero hn (hzm k)) (hs_ne k)
      have hu1 : 1 - (z k * s k)⁻¹ ≠ 0 := sub_ne_zero.mpr fun h =>
        hs_ne1 k (z k) (hzm k) (inv_eq_one.mp h.symm)
      have hfac_u : w ⟨k.1 + 1, by omega⟩ - z k * s k * w ⟨k.1 + 1, by omega⟩ =
          (-(z k * s k * w ⟨k.1 + 1, by omega⟩)) * (1 - (z k * s k)⁻¹) := by
        rw [mul_sub, mul_one, neg_mul, sub_neg_eq_add, mul_right_comm (z k * s k),
          mul_inv_cancel₀ hu, one_mul]
        ring
      rw [hrec, hfac_u, div_eq_mul_inv, mul_assoc,
        mul_left_comm (1 - (z k * s k)⁻¹), mul_inv_cancel₀ hu1, mul_one]
      ring
    rw [hvsplit]
    calc (∏ j : Fin m, w ⟨j.1, by omega⟩) *
          ((∏ k : Fin m, (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩)) *
            (∏ a : Fin L, ∏ b : Fin L, if a.1 + 2 ≤ b.1 then w b - w a else 1)) *
          (∏ k : Fin m, ((1 - (x k)⁻¹) / (1 - (z k * s k)⁻¹)))
        = (∏ j : Fin m, w ⟨j.1, by omega⟩) *
          ((∏ k : Fin m, (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩)) *
            (∏ k : Fin m, ((1 - (x k)⁻¹) / (1 - (z k * s k)⁻¹)))) *
          (∏ a : Fin L, ∏ b : Fin L, if a.1 + 2 ≤ b.1 then w b - w a else 1) := by ring
      _ = (∏ k : Fin m, ((x k)⁻¹ - 1)) *
          (((∏ j : Fin m, w ⟨j.1, by omega⟩) * (∏ j : Fin m, w ⟨j.1, by omega⟩)) *
            (∏ a : Fin L, ∏ b : Fin L, if a.1 + 2 ≤ b.1 then w b - w a else 1)) := by
          rw [hcancel]; ring
      _ = _ := by rw [← Finset.prod_mul_distrib]; simp_rw [← sq]; rfl
  rw [Finset.sum_congr rfl hvand_cancel, ← Finset.mul_sum]
  have hxi_bij :
      ∑ z ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n),
        ((∏ j : Fin m, wOf (xiOf z) ⟨j.1, by omega⟩ ^ 2) *
          ∏ a : Fin L, ∏ b : Fin L,
            if a.1 + 2 ≤ b.1 then wOf (xiOf z) b - wOf (xiOf z) a else 1) =
      ∑ ξ ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n),
        ((∏ j : Fin m, wOf ξ ⟨j.1, by omega⟩ ^ 2) *
          ∏ a : Fin L, ∏ b : Fin L, if a.1 + 2 ≤ b.1 then wOf ξ b - wOf ξ a else 1) := by
    let invXi : (Fin m → ℂ) → Fin m → ℂ := fun ξ k =>
      ξ k * (if hk : k.1 + 1 < m then (ξ ⟨k.1 + 1, hk⟩)⁻¹ else 1)
    have hleft : ∀ z ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n), invXi (xiOf z) = z := by
      intro z hz
      ext k
      simp only [invXi, xiOf]
      rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m => if k.1 ≤ i.1 then z i else 1)
        (Finset.mem_univ k), if_pos le_rfl]
      by_cases hk : k.1 + 1 < m
      · rw [dif_pos hk]
        have htail : ∏ i ∈ Finset.univ.erase k, (if k.1 ≤ i.1 then z i else 1) =
            ∏ i : Fin m, if k.1 + 1 ≤ i.1 then z i else 1 := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun i : Fin m => if k.1 + 1 ≤ i.1 then z i else 1) (Finset.mem_univ k),
            if_neg (by omega), one_mul]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i.1 ≠ k.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hiff : (k.1 ≤ i.1) ↔ (k.1 + 1 ≤ i.1) := by omega
          simp [hiff]
        have htnz : (∏ i : Fin m, if k.1 + 1 ≤ i.1 then z i else 1) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => by
            split_ifs
            · exact mem_rootsFinset_ne_zero hn (Fintype.mem_piFinset.mp hz i)
            · exact one_ne_zero
        rw [htail, mul_assoc, mul_inv_cancel₀ htnz, mul_one]
      · rw [dif_neg hk, mul_one]
        have htail : ∏ i ∈ Finset.univ.erase k, (if k.1 ≤ i.1 then z i else 1) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hne : i.1 ≠ k.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have := i.2
            exact if_neg (by omega)
        rw [htail, mul_one]
    have hright : ∀ ξ ∈ Fintype.piFinset (fun _ : Fin m => rootsFinset n), xiOf (invXi ξ) = ξ := by
      intro ξ hξ
      ext j
      have hind : ∀ d : ℕ, (hj : m - 1 - d < m) →
          xiOf (invXi ξ) ⟨m - 1 - d, hj⟩ = ξ ⟨m - 1 - d, hj⟩ := by
        intro d
        induction d with
        | zero =>
          intro hj
          simp only [xiOf, Nat.sub_zero]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨m - 1, hj⟩), if_pos le_rfl]
          have h1 : ∏ i ∈ Finset.univ.erase ⟨m - 1, hj⟩,
              (if m - 1 ≤ i.1 then invXi ξ i else 1) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hne : i.1 ≠ m - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have := i.2
              exact if_neg (by omega)
          rw [h1, mul_one]
          simp only [invXi, dif_neg (by omega : ¬ m - 1 + 1 < m), mul_one]
        | succ d ih =>
          intro hj
          by_cases hpos : m - 1 ≤ d
          · have h0 : m - 1 - (d + 1) = m - 1 - d := by omega
            simpa [h0] using ih (by omega)
          · have hlt : m - 1 - (d + 1) + 1 < m := by omega
            have hnext : m - 1 - (d + 1) + 1 = m - 1 - d := by omega
            simp only [xiOf]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨m - 1 - (d + 1), hj⟩),
              if_pos le_rfl]
            have htail : ∏ i ∈ Finset.univ.erase ⟨m - 1 - (d + 1), hj⟩,
                (if m - 1 - (d + 1) ≤ i.1 then invXi ξ i else 1) =
                xiOf (invXi ξ) ⟨m - 1 - d, by omega⟩ := by
              simp only [xiOf]
              rw [← Finset.mul_prod_erase Finset.univ
                (fun i : Fin m => if m - 1 - d ≤ i.1 then invXi ξ i else 1)
                (Finset.mem_univ ⟨m - 1 - (d + 1), hj⟩), if_neg (by dsimp only; omega), one_mul]
              refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i.1 ≠ m - 1 - (d + 1) := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have hiff : (m - 1 - (d + 1) ≤ i.1) ↔ (m - 1 - d ≤ i.1) := by omega
              simp [hiff]
            rw [htail, ih (by omega)]
            simp only [invXi, dif_pos hlt]
            have hfeq : (⟨m - 1 - (d + 1) + 1, hlt⟩ : Fin m) = ⟨m - 1 - d, by omega⟩ :=
              Fin.ext hnext
            rw [hfeq, mul_assoc, inv_mul_cancel₀
              (mem_rootsFinset_ne_zero hn (Fintype.mem_piFinset.mp hξ _)), mul_one]
      have hjeq : j = ⟨m - 1 - (m - 1 - j.1), by have := j.2; omega⟩ :=
        Fin.ext (by dsimp only; have := j.2; omega)
      conv_lhs => rw [hjeq]
      conv_rhs => rw [hjeq]
      exact hind (m - 1 - j.1) _
    refine Finset.sum_bij (fun z _ => xiOf z) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      refine Fintype.mem_piFinset.mpr fun j => (mem_rootsFinset_iff hn _).mpr ?_
      simp only [xiOf, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun k _ => ?_
      split_ifs
      · exact (mem_rootsFinset_iff hn _).mp (Fintype.mem_piFinset.mp hz k)
      · exact one_pow n
    · intro z₁ hz₁ z₂ hz₂ h
      rw [← hleft z₁ hz₁, ← hleft z₂ hz₂, h]
    · intro ξ hξ
      refine ⟨invXi ξ, Fintype.mem_piFinset.mpr fun k => (mem_rootsFinset_iff hn _).mpr ?_,
        hright ξ hξ⟩
      simp only [invXi, mul_pow]
      rw [(mem_rootsFinset_iff hn _).mp (Fintype.mem_piFinset.mp hξ k), one_mul]
      split_ifs with hk
      · rw [inv_pow, (mem_rootsFinset_iff hn _).mp (Fintype.mem_piFinset.mp hξ ⟨k.1 + 1, hk⟩),
          inv_one]
      · exact one_pow n
  rw [hxi_bij, mul_left_comm, root_average_degree_pinch hn2 S]
  have hS_prod : ∏ j : Fin m, S j ^ n = ∏ k : Fin m, x k ^ (k.1 + 1) := by
    simp only [S, ← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp_rw [apply_ite (· ^ n), hs_pow, one_pow]
    have hfil : (∏ j : Fin m, if j.1 ≤ k.1 then x k else 1) =
        x k ^ (Finset.univ.filter fun j : Fin m => j.1 ≤ k.1).card := by
      rw [← Finset.prod_filter, Finset.prod_const]
    rw [hfil]
    congr 1
    have hcard : (Finset.univ.filter fun j : Fin m => j.1 ≤ k.1).card =
        (Finset.range (k.1 + 1)).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj; have := (Finset.mem_filter.mp hj).2; rw [Finset.mem_range]; omega
      · intro _ _ _ _ h; exact Fin.ext h
      · intro i hi
        rw [Finset.mem_range] at hi
        have := k.2
        exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
    rw [hcard, Finset.card_range]
  rw [hS_prod]
  have hsign : (∏ k : Fin m, ((x k)⁻¹ - 1)) * (∏ k : Fin m, x k ^ (k.1 + 1)) =
      (-1 : ℂ) ^ m * ∏ k : Fin m, (x k ^ (k.1 + 1) - x k ^ k.1) := by
    have h1 : ∀ k : Fin m, ((x k)⁻¹ - 1) * x k ^ (k.1 + 1) =
        (-1 : ℂ) * (x k ^ (k.1 + 1) - x k ^ k.1) := by
      intro k
      have hxk := hx_ne k
      rw [pow_succ]
      field_simp
      ring
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin]
  have heven : (-1 : ℂ) ^ m = 1 := by
    have hm_eq : m = 2 * (n - 1) := by dsimp only [m]; omega
    rw [hm_eq, pow_mul, neg_one_sq, one_pow]
  rw [hsign, heven, one_mul]

/-! ## Section 4: Full quotient-fiber classification and late-growing specializations -/

/-- **Full `S_{2n-1}` prefix-quotient fiber classification**: for every `n ≥ 1` and every tuple
`c : Fin (2n - 2) → ℕ`, the signed count of permutations `τ ∈ S_{2n-1}` with
`⌊S_{k+1}(τ) / n⌋ = c_k` for all `k` equals `(-1)^{∑_k (k + 1 - c_k)}` when `c_k ∈ {k, k + 1}` for
every `k`, and `0` otherwise. -/
theorem signedSum_perm_quotient_fiber {n : ℕ} (hn : 1 ≤ n) (c : Fin (2 * n - 2) → ℕ) :
    (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * n - 1)) =>
        ∀ k : Fin (2 * n - 2), permPrefixSum (2 * n - 1) τ (k.1 + 1) / n = c k),
      (Equiv.Perm.sign τ : ℤ)) =
    if ∀ k : Fin (2 * n - 2), c k = k.1 ∨ c k = k.1 + 1 then
      (-1 : ℤ) ^ (∑ k : Fin (2 * n - 2), (k.1 + 1 - c k))
    else 0 := by
  let m := 2 * n - 2
  let μ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm c
  have hpoly := congrArg (MvPolynomial.coeff μ) (quotientPoly_eq_prod hn)
  have hlhs : MvPolynomial.coeff μ (quotientPoly n) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * n - 1)) =>
          ∀ k : Fin m, permPrefixSum (2 * n - 1) τ (k.1 + 1) / n = c k),
        (Equiv.Perm.sign τ : ℤ) := by
    rw [quotientPoly, MvPolynomial.coeff_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MvPolynomial.coeff_C_mul]
    have hmon : (∏ k : Fin m, (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^
        (permPrefixSum (2 * n - 1) τ (k.1 + 1) / n)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k : Fin m =>
          permPrefixSum (2 * n - 1) τ (k.1 + 1) / n) 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
      rfl
    rw [hmon, MvPolynomial.coeff_monomial]
    have hiff : (Finsupp.equivFunOnFinite.symm fun k : Fin m =>
        permPrefixSum (2 * n - 1) τ (k.1 + 1) / n) = μ ↔
        ∀ k : Fin m, permPrefixSum (2 * n - 1) τ (k.1 + 1) / n = c k := by
      constructor
      · intro h k; exact congrFun (congrArg Finsupp.equivFunOnFinite h) k
      · intro h; apply Finsupp.equivFunOnFinite.injective; ext k; exact h k
    by_cases h : ∀ k : Fin m, permPrefixSum (2 * n - 1) τ (k.1 + 1) / n = c k
    · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
    · rw [if_neg (fun he => h (hiff.mp he)), if_neg h, mul_zero]
  have hrhs : MvPolynomial.coeff μ
      (∏ k : Fin m, ((MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ (k.1 + 1) -
        MvPolynomial.X k ^ k.1)) =
      if ∀ k : Fin m, c k = k.1 ∨ c k = k.1 + 1 then
        (-1 : ℤ) ^ (∑ k : Fin m, (k.1 + 1 - c k))
      else 0 := by
    have hsub_p : (∏ k : Fin m,
        ((MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ (k.1 + 1) - MvPolynomial.X k ^ k.1)) =
        ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
          (∏ k ∈ A, (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ (k.1 + 1)) *
          (∏ k ∈ Finset.univ \ A, -((MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ k.1)) := by
      simp_rw [sub_eq_add_neg]; exact Finset.prod_add _ _ _
    rw [hsub_p, MvPolynomial.coeff_sum]
    have hterm : ∀ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        MvPolynomial.coeff μ
          ((∏ k ∈ A, (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ (k.1 + 1)) *
           (∏ k ∈ Finset.univ \ A, -((MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ k.1))) =
        if ∀ k : Fin m, c k = (if k ∈ A then k.1 + 1 else k.1) then
          (-1 : ℤ) ^ (Finset.univ \ A).card
        else 0 := by
      intro A _
      have hneg : ∏ k ∈ Finset.univ \ A, -((MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ k.1) =
          MvPolynomial.C ((-1 : ℤ) ^ (Finset.univ \ A).card) *
            ∏ k ∈ Finset.univ \ A, MvPolynomial.X k ^ k.1 := by
        have h1 : ∀ k ∈ Finset.univ \ A,
            -((MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ k.1) =
            MvPolynomial.C (-1 : ℤ) * MvPolynomial.X k ^ k.1 := fun _ _ => by simp
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, ← map_pow]
      rw [hneg, mul_left_comm, MvPolynomial.coeff_C_mul]
      have hcomb : (∏ k ∈ A, (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ (k.1 + 1)) *
          (∏ k ∈ Finset.univ \ A, MvPolynomial.X k ^ k.1) =
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun k : Fin m => if k ∈ A then k.1 + 1 else k.1) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
        change _ = ∏ k : Fin m,
          (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ (if k ∈ A then k.1 + 1 else k.1)
        have h1 : ∏ k ∈ A, (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ (k.1 + 1) =
            ∏ k ∈ A, MvPolynomial.X k ^ (if k ∈ A then k.1 + 1 else k.1) :=
          Finset.prod_congr rfl fun k hk => by rw [if_pos hk]
        have h2 : ∏ k ∈ Finset.univ \ A, (MvPolynomial.X k : MvPolynomial (Fin m) ℤ) ^ k.1 =
            ∏ k ∈ Finset.univ \ A, MvPolynomial.X k ^ (if k ∈ A then k.1 + 1 else k.1) :=
          Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.mem_sdiff.mp hk).2]
        have hcompl : Finset.univ \ A = Aᶜ := by ext k; simp
        rw [h1, h2, hcompl, Finset.prod_mul_prod_compl]
      rw [hcomb, MvPolynomial.coeff_monomial]
      have hiff : (Finsupp.equivFunOnFinite.symm fun k : Fin m =>
          if k ∈ A then k.1 + 1 else k.1) = μ ↔
          ∀ k : Fin m, c k = (if k ∈ A then k.1 + 1 else k.1) := by
        constructor
        · intro h k; exact (congrFun (congrArg Finsupp.equivFunOnFinite h) k).symm
        · intro h; apply Finsupp.equivFunOnFinite.injective; ext k; exact (h k).symm
      by_cases h : ∀ k : Fin m, c k = (if k ∈ A then k.1 + 1 else k.1)
      · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
      · rw [if_neg (fun he => h (hiff.mp he)), if_neg h, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hall : ∀ k : Fin m, c k = k.1 ∨ c k = k.1 + 1
    · rw [if_pos hall]
      let A₀ : Finset (Fin m) := Finset.univ.filter fun k => c k = k.1 + 1
      have hmatch : ∀ A ∈ (Finset.univ : Finset (Fin m)).powerset,
          (∀ k : Fin m, c k = (if k ∈ A then k.1 + 1 else k.1)) ↔ A = A₀ := by
        intro A _
        constructor
        · intro h; ext k
          simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, h k]
          by_cases hk : k ∈ A <;> simp [hk]
        · rintro rfl k
          simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hall k with h0 | h1
          · simp [h0]
          · simp [h1]
      have hrw : ∀ A ∈ (Finset.univ : Finset (Fin m)).powerset,
          (if ∀ k : Fin m, c k = (if k ∈ A then k.1 + 1 else k.1) then
            (-1 : ℤ) ^ (Finset.univ \ A).card else 0) =
          if A = A₀ then (-1 : ℤ) ^ (Finset.univ \ A₀).card else 0 := by
        intro A hA
        by_cases he : A = A₀
        · rw [if_pos ((hmatch A hA).mpr he), if_pos he, he]
        · rw [if_neg (fun h => he ((hmatch A hA).mp h)), if_neg he]
      rw [Finset.sum_congr rfl hrw, Finset.sum_ite_eq',
        if_pos (Finset.mem_powerset.mpr (Finset.subset_univ A₀))]
      congr 1
      have hcard : (Finset.univ \ A₀).card = ∑ k : Fin m, (k.1 + 1 - c k) := by
        have h1 : ∀ k : Fin m, k.1 + 1 - c k = if k ∈ Finset.univ \ A₀ then 1 else 0 := by
          intro k
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, A₀, Finset.mem_filter]
          rcases hall k with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_boole, Nat.cast_id,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hcard
    · rw [if_neg hall]
      refine Finset.sum_eq_zero fun A _ => if_neg fun h => hall fun k => ?_
      rw [h k]
      by_cases hk : k ∈ A
      · exact Or.inr (if_pos hk)
      · exact Or.inl (if_neg hk)
  rw [← hlhs, hpoly, hrhs]

private theorem sign_revPerm_odd {n : ℕ} (hn : 1 ≤ n) :
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (2 * n - 1))) : ℤ) =
      (-1 : ℤ) ^ (n - 1) := by
  let sw : ℕ → Equiv.Perm (Fin (2 * n - 1)) := fun i =>
    if hi : i < n - 1 then Equiv.swap ⟨i, by omega⟩ ⟨2 * n - 2 - i, by omega⟩ else 1
  have hprod : (Fin.revPerm : Equiv.Perm (Fin (2 * n - 1))) =
      ((List.range (n - 1)).map sw).prod := by
    have hact : ∀ (k : ℕ), k ≤ n - 1 → ∀ x : Fin (2 * n - 1),
        ((List.range k).map sw).prod x =
          if x.1 < k ∨ 2 * n - 1 - k ≤ x.1 then x.rev else x := by
      intro k
      induction k with
      | zero => intro _ x; have := x.2; simp; omega
      | succ k ih =>
        intro hk x
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, Equiv.Perm.mul_apply, ih (by omega)]
        have hlt : k < n - 1 := by omega
        have hx := x.2
        by_cases hxk : x.1 = k
        · have hxe : x = ⟨k, by omega⟩ := Fin.ext hxk
          have hsw : sw k x = ⟨2 * n - 2 - k, by omega⟩ := by
            simp only [sw, dif_pos hlt, hxe, Equiv.swap_apply_left]
          have hnc : ¬ ((sw k x).1 < k ∨ 2 * n - 1 - k ≤ (sw k x).1) := by
            rw [hsw]; dsimp only; omega
          have hc2 : x.1 < k + 1 ∨ 2 * n - 1 - (k + 1) ≤ x.1 := Or.inl (by omega)
          rw [if_neg hnc, if_pos hc2, hsw]; ext; simp only [Fin.val_rev]; omega
        · by_cases hxr : x.1 = 2 * n - 2 - k
          · have hxe : x = ⟨2 * n - 2 - k, by omega⟩ := Fin.ext hxr
            have hsw : sw k x = ⟨k, by omega⟩ := by
              simp only [sw, dif_pos hlt, hxe, Equiv.swap_apply_right]
            have hnc : ¬ ((sw k x).1 < k ∨ 2 * n - 1 - k ≤ (sw k x).1) := by
              rw [hsw]; dsimp only; omega
            have hc2 : x.1 < k + 1 ∨ 2 * n - 1 - (k + 1) ≤ x.1 := Or.inr (by omega)
            rw [if_neg hnc, if_pos hc2, hsw]; ext; simp only [Fin.val_rev]; omega
          · have hswx : sw k x = x := by
              simp only [sw, dif_pos hlt]
              exact Equiv.swap_apply_of_ne_of_ne (fun h => hxk (congrArg Fin.val h))
                (fun h => hxr (congrArg Fin.val h))
            rw [hswx]
            by_cases hc1 : x.1 < k ∨ 2 * n - 1 - k ≤ x.1
            · rw [if_pos hc1, if_pos (by omega : x.1 < k + 1 ∨ 2 * n - 1 - (k + 1) ≤ x.1)]
            · rw [if_neg hc1, if_neg (by omega : ¬ (x.1 < k + 1 ∨ 2 * n - 1 - (k + 1) ≤ x.1))]
    ext x
    rw [hact (n - 1) le_rfl x, Fin.revPerm_apply]
    by_cases hmid : x.1 = n - 1
    · have hnc : ¬ (x.1 < n - 1 ∨ 2 * n - 1 - (n - 1) ≤ x.1) := by omega
      rw [if_neg hnc]; simp [Fin.rev]; omega
    · have hc : x.1 < n - 1 ∨ 2 * n - 1 - (n - 1) ≤ x.1 := by have := x.2; omega
      rw [if_pos hc]
  have hsign_sw : ∀ i ∈ List.range (n - 1), Equiv.Perm.sign (sw i) = -1 := by
    intro i hi
    have hlt : i < n - 1 := List.mem_range.mp hi
    simp only [sw, dif_pos hlt]
    exact Equiv.Perm.sign_swap (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
  have hunit : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (2 * n - 1))) =
      (-1 : ℤˣ) ^ (n - 1) := by
    rw [hprod, map_list_prod, List.map_map]
    have hmap : List.map (Equiv.Perm.sign ∘ sw) (List.range (n - 1)) =
        List.replicate (n - 1) (-1 : ℤˣ) := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun u hu => ?_⟩
      rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
      exact hsign_sw i hi
    rw [hmap, List.prod_replicate]
  rw [hunit, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

private def liftRevEquiv {n : ℕ} (hn : 1 ≤ n) :
    Equiv.Perm (Fin (2 * n - 1)) ≃
      {σ : Equiv.Perm (Fin (2 * n)) // ∀ i : Fin (2 * n), i.1 = 0 → (σ i).1 = 0} := by
  let e : Fin ((2 * n - 1) + 1) ≃ Fin (2 * n) := finCongr (by omega)
  let emb : Equiv.Perm (Fin (2 * n - 1)) → Equiv.Perm (Fin ((2 * n - 1) + 1)) :=
    fun π => Equiv.Perm.decomposeFin.symm (0, π)
  refine
    { toFun := fun τ =>
        ⟨e.symm.trans ((emb (Fin.revPerm.trans τ)).trans e), fun i hi => ?_⟩
      invFun := fun σ =>
        Fin.revPerm.trans (Equiv.Perm.decomposeFin (e.trans (σ.1.trans e.symm))).2
      left_inv := fun τ => ?_
      right_inv := fun σ => ?_ }
  · have hi0 : e.symm i = 0 := Fin.ext hi
    change (e (Equiv.Perm.decomposeFin.symm (0, Fin.revPerm.trans τ) (e.symm i))).1 = 0
    rw [hi0, Equiv.Perm.decomposeFin_symm_apply_zero]
    rfl
  · ext j
    have h2 : e.trans ((e.symm.trans ((emb (Fin.revPerm.trans τ)).trans e)).trans e.symm) =
        emb (Fin.revPerm.trans τ) := by
      ext x; simp
    simp [h2, emb]
  · apply Subtype.ext
    ext i
    let π := e.trans (σ.1.trans e.symm)
    have hπ0 : (Equiv.Perm.decomposeFin π).1 = 0 := by
      have h := Equiv.Perm.decomposeFin_symm_apply_zero
        (Equiv.Perm.decomposeFin π).1 (Equiv.Perm.decomposeFin π).2
      rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
      rw [← h]
      exact Fin.ext (σ.2 (e 0) rfl)
    have hrr : Fin.revPerm.trans (Fin.revPerm.trans (Equiv.Perm.decomposeFin π).2) =
        (Equiv.Perm.decomposeFin π).2 := by
      ext j; simp
    dsimp only [Equiv.trans_apply, emb]
    rw [hrr, ← hπ0, Prod.mk.eta, Equiv.symm_apply_apply]
    simp [π]

private theorem liftRevEquiv_sign {n : ℕ} (hn : 1 ≤ n) (τ : Equiv.Perm (Fin (2 * n - 1))) :
    (Equiv.Perm.sign ((liftRevEquiv hn τ).1) : ℤ) =
      (-1 : ℤ) ^ (n - 1) * (Equiv.Perm.sign τ : ℤ) := by
  let e : Fin ((2 * n - 1) + 1) ≃ Fin (2 * n) := finCongr (by omega)
  let π : Equiv.Perm (Fin (2 * n - 1)) := Fin.revPerm.trans τ
  have hconj : Equiv.Perm.sign ((liftRevEquiv hn τ).1) =
      Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, π)) :=
    Equiv.Perm.sign_permCongr e (Equiv.Perm.decomposeFin.symm (0, π))
  rw [hconj, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
  have hmul : π = τ * Fin.revPerm := rfl
  rw [hmul, Equiv.Perm.sign_mul, Units.val_mul, sign_revPerm_odd hn, mul_comm]

private theorem liftRevEquiv_revStepSum {n : ℕ} (hn : 1 ≤ n)
    (τ : Equiv.Perm (Fin (2 * n - 1))) {k : ℕ} (hk : k ≤ 2 * n - 1) :
    revStepSum n (liftRevEquiv hn τ).1 k = permPrefixSum (2 * n - 1) τ k := by
  simp only [revStepSum, permPrefixSum]
  have hval : ∀ j : Fin (2 * n), (hjk : j.1 < k) →
      ((liftRevEquiv hn τ).1 j.rev).1 = (τ ⟨j.1, by omega⟩).1 + 1 := by
    intro j hjk
    let e : Fin ((2 * n - 1) + 1) ≃ Fin (2 * n) := finCongr (by omega)
    let r : Fin (2 * n - 1) := ⟨2 * n - 2 - j.1, by omega⟩
    have hjr : e.symm j.rev = r.succ := by
      ext; simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_rev,
        Fin.val_succ, r]; omega
    have hrr : Fin.revPerm r = ⟨j.1, by omega⟩ := by
      ext; simp [Fin.revPerm, Fin.rev, r]; omega
    change (e (Equiv.Perm.decomposeFin.symm (0, Fin.revPerm.trans τ)
      (e.symm j.rev))).1 = (τ ⟨j.1, by omega⟩).1 + 1
    rw [hjr, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
    simp [hrr, e]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj => ⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
    ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    have hik : i.1 < k := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩
  · intro j hj; exact hval j (Finset.mem_filter.mp hj).2

private theorem lateExcess_last_eq {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin (2 * n))}
    (hσ : σ ∈ lateGrowingPerms n) : lateExcess n σ (2 * n - 1) = n := by
  have h0 : (σ ⟨0, by omega⟩).1 = 0 := ((mem_lateGrowingPerms_iff n σ).mp hσ).1 ⟨0, by omega⟩ rfl
  have hklt : 2 * n - 1 < 2 * n := by omega
  have hfull := revStepSum_succ n σ hklt
  have hsub : 2 * n - 1 + 1 = 2 * n := by omega
  rw [hsub, revStepSum_full] at hfull
  have hrev : (⟨2 * n - 1, hklt⟩ : Fin (2 * n)).rev = ⟨0, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [hrev, h0, add_zero] at hfull
  rw [lateExcess, ← hfull]
  cases n with
  | zero => omega
  | succ n' =>
    have h1 : 2 * (n' + 1) - 1 = 2 * n' + 1 := by omega
    rw [h1, Nat.add_sub_cancel]
    have h2 : (n' + 1) * (2 * n' + 1) = 2 * n' * (n' + 1) + (n' + 1) := by ring
    rw [h2, Nat.add_sub_cancel_left]

/-- **Late-growing quotient-fiber localization**: for every `n ≥ 1` and every
`q : Fin (2n - 1) → ℕ`, the signed count of late-growing permutations `σ ∈ Φ_n` with
`⌊E_{k+1}(σ) / n⌋ = q(k)` for all `k : Fin (2n - 1)` equals `(-1)^{n-1}` when `q(k) = 1` for all
`k`, and `0` otherwise. -/
theorem signedSum_lateGrowing_quotient_fiber {n : ℕ} (hn : 1 ≤ n) (q : Fin (2 * n - 1) → ℕ) :
    (∑ σ ∈ (lateGrowingPerms n).filter
        (fun σ => ∀ k : Fin (2 * n - 1), lateExcess n σ (k.1 + 1) / n = q k),
      (Equiv.Perm.sign σ : ℤ)) =
    if ∀ k : Fin (2 * n - 1), q k = 1 then (-1 : ℤ) ^ (n - 1) else 0 := by
  let kLast : Fin (2 * n - 1) := ⟨2 * n - 2, by omega⟩
  by_cases hpos : (∀ k : Fin (2 * n - 1), 1 ≤ q k) ∧ q kLast = 1
  · let c : Fin (2 * n - 2) → ℕ := fun k => k.1 + q ⟨k.1, by omega⟩
    have hbij :
        (∑ σ ∈ (lateGrowingPerms n).filter
            (fun σ => ∀ k : Fin (2 * n - 1), lateExcess n σ (k.1 + 1) / n = q k),
          (Equiv.Perm.sign σ : ℤ)) =
        (-1 : ℤ) ^ (n - 1) *
          ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * n - 1)) =>
              ∀ k : Fin (2 * n - 2), permPrefixSum (2 * n - 1) τ (k.1 + 1) / n = c k),
            (Equiv.Perm.sign τ : ℤ) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun τ _ => (liftRevEquiv hn τ).1) ?_ ?_ ?_ ?_
      · intro τ hτ
        have hτc := (Finset.mem_filter.mp hτ).2
        have hmem_lg : (liftRevEquiv hn τ).1 ∈ lateGrowingPerms n := by
          rw [mem_lateGrowingPerms_iff]
          refine ⟨(liftRevEquiv hn τ).2, fun k hk => ?_⟩
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          rcases eq_or_lt_of_le hk2 with rfl | hklt
          · have h0 : ((liftRevEquiv hn τ).1 ⟨0, by omega⟩).1 = 0 :=
              (liftRevEquiv hn τ).2 ⟨0, by omega⟩ rfl
            have hfull := revStepSum_succ n (liftRevEquiv hn τ).1 (by omega : 2 * n - 1 < 2 * n)
            have hsub : 2 * n - 1 + 1 = 2 * n := by omega
            rw [hsub, revStepSum_full] at hfull
            have hrev : (⟨2 * n - 1, by omega⟩ : Fin (2 * n)).rev = ⟨0, by omega⟩ := by
              ext; simp only [Fin.val_rev]; omega
            rw [hrev, h0, add_zero] at hfull
            rw [lateExcess, ← hfull]
            have hmul : (2 * n - 1 - 1) * n + n = n * (2 * n - 1) := by
              cases n with
              | zero => omega
              | succ n' =>
                have : 2 * (n' + 1) - 1 = 2 * n' + 1 := by omega
                rw [this, Nat.add_sub_cancel]; ring
            omega
          · let fk : Fin (2 * n - 2) := ⟨k - 1, by omega⟩
            have hdiv := hτc fk
            have hfk1 : fk.1 + 1 = k := by dsimp [fk]; omega
            rw [hfk1] at hdiv
            have hq1 : 1 ≤ q ⟨k - 1, by omega⟩ := hpos.1 _
            have hge_c : k ≤ c fk := by dsimp [c, fk]; omega
            have hsum_ge : k * n ≤ permPrefixSum (2 * n - 1) τ k := by
              have h1 := Nat.div_mul_le_self (permPrefixSum (2 * n - 1) τ k) n
              rw [hdiv] at h1
              exact le_trans (Nat.mul_le_mul_right n hge_c) h1
            rw [lateExcess, liftRevEquiv_revStepSum hn τ hk2]
            have : k * n = (k - 1) * n + n := by
              cases k with
              | zero => omega
              | succ k' => simp [Nat.succ_mul]
            omega
        refine Finset.mem_filter.mpr ⟨hmem_lg, fun k => ?_⟩
        by_cases hklt : k.1 < 2 * n - 2
        · let fk : Fin (2 * n - 2) := ⟨k.1, hklt⟩
          have hdiv := hτc fk
          rw [lateExcess, liftRevEquiv_revStepSum hn τ (by have := k.2; omega),
            Nat.add_sub_cancel]
          have hsub_div : (permPrefixSum (2 * n - 1) τ (k.1 + 1) - k.1 * n) / n =
              permPrefixSum (2 * n - 1) τ (k.1 + 1) / n - k.1 := by
            set S := permPrefixSum (2 * n - 1) τ (k.1 + 1)
            have hge : k.1 * n ≤ S := by
              have h1 := Nat.div_mul_le_self S n
              change S / n = c fk at hdiv
              rw [hdiv] at h1
              have : k.1 ≤ c fk := by dsimp [c, fk]; omega
              exact le_trans (Nat.mul_le_mul_right n this) h1
            have heq : S = (S - k.1 * n) + n * k.1 := by rw [Nat.mul_comm n k.1]; omega
            conv_rhs => rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.add_sub_cancel]
          rw [hsub_div]
          change permPrefixSum (2 * n - 1) τ (fk.1 + 1) / n - k.1 = q k
          rw [hdiv]
          dsimp [c, fk]; omega
        · have hke : k = kLast := Fin.ext (by have := k.2; dsimp [kLast]; omega)
          rw [hke, show kLast.1 + 1 = 2 * n - 1 by dsimp [kLast]; omega,
            lateExcess_last_eq hn hmem_lg, Nat.div_self (by omega), hpos.2]
      · intro τ₁ _ τ₂ _ h
        exact (liftRevEquiv hn).injective (Subtype.ext h)
      · intro σ hσ
        rcases Finset.mem_filter.mp hσ with ⟨hσlg, hσq⟩
        rcases (mem_lateGrowingPerms_iff n σ).mp hσlg with ⟨hfix, hlg_ex⟩
        let τ := (liftRevEquiv hn).symm ⟨σ, hfix⟩
        have hτσ : (liftRevEquiv hn τ).1 = σ :=
          congrArg Subtype.val ((liftRevEquiv hn).apply_symm_apply ⟨σ, hfix⟩)
        refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, fun fk => ?_⟩, hτσ⟩
        have hkmem : fk.1 + 1 ∈ Finset.Icc 1 (2 * n - 1) := by
          have := fk.2; rw [Finset.mem_Icc]; omega
        have hqk := hσq ⟨fk.1, by have := fk.2; omega⟩
        have hge : n ≤ lateExcess n σ (fk.1 + 1) := hlg_ex _ hkmem
        rw [← liftRevEquiv_revStepSum hn τ (by have := fk.2; omega), hτσ]
        simp only [lateExcess, Nat.add_sub_cancel] at hqk hge
        have hsum_eq : revStepSum n σ (fk.1 + 1) =
            (revStepSum n σ (fk.1 + 1) - fk.1 * n) + n * fk.1 := by
          rw [Nat.mul_comm n fk.1]; omega
        rw [hsum_eq, Nat.add_mul_div_left _ _ (by omega), hqk]
        dsimp [c]; omega
      · intro τ _; exact (liftRevEquiv_sign hn τ).symm
    rw [hbij, signedSum_perm_quotient_fiber hn c]
    have hiff : (∀ k : Fin (2 * n - 2), c k = k.1 ∨ c k = k.1 + 1) ↔
        (∀ k : Fin (2 * n - 1), q k = 1) := by
      constructor
      · intro hc k
        by_cases hklt : k.1 < 2 * n - 2
        · have hck := hc ⟨k.1, hklt⟩
          dsimp only [c] at hck
          have hfin : (⟨k.1, by omega⟩ : Fin (2 * n - 1)) = k := Fin.ext rfl
          rw [hfin] at hck
          have hq1 := hpos.1 k
          omega
        · have hke : k = kLast := Fin.ext (by have := k.2; dsimp [kLast]; omega)
          rw [hke]; exact hpos.2
      · intro hq fk
        have h1 := hq ⟨fk.1, by have := fk.2; omega⟩
        exact Or.inr (by dsimp [c]; omega)
    by_cases hall : ∀ k : Fin (2 * n - 1), q k = 1
    · rw [if_pos (hiff.mpr hall), if_pos hall]
      have h0 : ∑ k : Fin (2 * n - 2), (k.1 + 1 - c k) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have h1 := hall ⟨k.1, by have := k.2; omega⟩
          dsimp [c]; omega
      rw [h0, pow_zero, mul_one]
    · rw [if_neg (fun h => hall (hiff.mp h)), if_neg hall, mul_zero]
  · have hnot1 : ¬ ∀ k : Fin (2 * n - 1), q k = 1 := fun h =>
      hpos ⟨fun k => by rw [h k], h kLast⟩
    rw [if_neg hnot1]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    rcases Finset.mem_filter.mp hσ with ⟨hσlg, hσq⟩
    exfalso
    apply hpos
    refine ⟨fun k => ?_, ?_⟩
    · rw [← hσq k]
      have hge := ((mem_lateGrowingPerms_iff n σ).mp hσlg).2 (k.1 + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by have := k.2; omega⟩)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hge)
    · rw [← hσq kLast, show kLast.1 + 1 = 2 * n - 1 by dsimp [kLast]; omega,
        lateExcess_last_eq hn hσlg, Nat.div_self (by omega)]

/-- **Universal multiplicative quotient-weight cancellation on `Φ_n`**: for every commutative ring
`R`, every `n ≥ 1`, and every family of weights `g : ℕ → ℕ → R`,
`∑_{σ ∈ Φ_n} sign(σ) • ∏_{k=1}^{2n-1} g k ⌊E_k(σ) / n⌋ = (-1)^{n-1} • ∏_{k=1}^{2n-1} g k 1`. -/
theorem signedSum_lateGrowing_prod_quotient {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (g : ℕ → ℕ → R) :
    (∑ σ ∈ lateGrowingPerms n, (Equiv.Perm.sign σ : ℤ) •
      ∏ k ∈ Finset.Icc 1 (2 * n - 1), g k (lateExcess n σ k / n)) =
    ((-1 : ℤ) ^ (n - 1)) • ∏ k ∈ Finset.Icc 1 (2 * n - 1), g k 1 := by
  let prof : Equiv.Perm (Fin (2 * n)) → Fin (2 * n - 1) → ℕ :=
    fun σ k => lateExcess n σ (k.1 + 1) / n
  let Q : Finset (Fin (2 * n - 1) → ℕ) := (lateGrowingPerms n).image prof
  rw [← Finset.sum_fiberwise_of_maps_to (g := prof) (t := Q)
    (fun σ hσ => Finset.mem_image_of_mem prof hσ)]
  have hfib : ∀ q ∈ Q,
      ∑ σ ∈ (lateGrowingPerms n).filter (fun σ => prof σ = q),
        (Equiv.Perm.sign σ : ℤ) •
          (∏ k ∈ Finset.Icc 1 (2 * n - 1), g k (lateExcess n σ k / n)) =
      if q = (fun _ => 1) then
        ((-1 : ℤ) ^ (n - 1)) • ∏ k ∈ Finset.Icc 1 (2 * n - 1), g k 1
      else 0 := by
    intro q _
    have hcongr : ∀ σ ∈ (lateGrowingPerms n).filter (fun σ => prof σ = q),
        (Equiv.Perm.sign σ : ℤ) •
          (∏ k ∈ Finset.Icc 1 (2 * n - 1), g k (lateExcess n σ k / n)) =
        (Equiv.Perm.sign σ : ℤ) •
          (∏ k : Fin (2 * n - 1), g (k.1 + 1) (q k)) := by
      intro σ hσ
      have hp : prof σ = q := (Finset.mem_filter.mp hσ).2
      congr 1
      symm
      refine Finset.prod_bij (fun k _ => k.1 + 1) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_Icc.mpr ⟨by omega, by have := k.2; omega⟩
      · intro _ _ _ _ h; exact Fin.ext (by omega)
      · intro l hl
        rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
        exact ⟨⟨l - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro k _; rw [← congrFun hp k]
    have hfeq : (lateGrowingPerms n).filter (fun σ => prof σ = q) =
        (lateGrowingPerms n).filter
          (fun σ => ∀ k : Fin (2 * n - 1), lateExcess n σ (k.1 + 1) / n = q k) := by
      ext σ; simp [prof, funext_iff]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_smul, hfeq,
      signedSum_lateGrowing_quotient_fiber hn q]
    by_cases hq1 : q = fun _ => 1
    · subst hq1
      simp only [implies_true, ↓reduceIte]
      congr 1
      refine Finset.prod_bij (fun k _ => k.1 + 1)
        (fun k _ => Finset.mem_Icc.mpr ⟨by omega, by have := k.2; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by omega))
        (fun l hl => ⟨⟨l - 1, by have := Finset.mem_Icc.mp hl; omega⟩,
          Finset.mem_univ _, by dsimp only; have := Finset.mem_Icc.mp hl; omega⟩)
        (fun _ _ => rfl)
    · have hnot : ¬ ∀ k : Fin (2 * n - 1), q k = 1 := fun h => hq1 (funext h)
      simp [hq1, hnot]
  rw [Finset.sum_congr rfl hfib, Finset.sum_ite_eq']
  by_cases hmem : (fun _ : Fin (2 * n - 1) => (1 : ℕ)) ∈ Q
  · rw [if_pos hmem]
  · exfalso
    have h0 := signedSum_lateGrowing_quotient_fiber hn (fun _ => 1)
    simp only [implies_true, ↓reduceIte] at h0
    have hemp : (lateGrowingPerms n).filter
        (fun σ => ∀ k : Fin (2 * n - 1), lateExcess n σ (k.1 + 1) / n = 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσlg, hall⟩
      exact hmem (Finset.mem_image.mpr ⟨σ, hσlg, funext hall⟩)
    rw [hemp, Finset.sum_empty] at h0
    exact pow_ne_zero (n - 1) (by norm_num : (-1 : ℤ) ≠ 0) h0.symm

/-- Late-growing parity identity (recovering the parity theorem of Shah and Kiselev, 2026): for
every `n ≥ 1`, `∑_{σ ∈ Φ_n} sign(σ) = (-1)^{n-1}`, so the counts of even and odd permutations in
`Φ_n` satisfy `|Φ_n^+| - |Φ_n^-| = (-1)^{n-1}` and differ in absolute value by `1`. -/
theorem lateGrowing_even_sub_odd {n : ℕ} (hn : 1 ≤ n) :
    (∑ σ ∈ lateGrowingPerms n, (Equiv.Perm.sign σ : ℤ)) = (-1 : ℤ) ^ (n - 1) ∧
    (((lateGrowingPerms n).filter (fun σ => Equiv.Perm.sign σ = 1)).card : ℤ) -
      (((lateGrowingPerms n).filter (fun σ => Equiv.Perm.sign σ = -1)).card : ℤ) =
      (-1 : ℤ) ^ (n - 1) := by
  have hsum : (∑ σ ∈ lateGrowingPerms n, (Equiv.Perm.sign σ : ℤ)) = (-1 : ℤ) ^ (n - 1) := by
    simpa using signedSum_lateGrowing_prod_quotient (R := ℤ) hn (fun _ _ => 1)
  refine ⟨hsum, ?_⟩
  rw [← hsum]
  let E := (lateGrowingPerms n).filter fun σ => Equiv.Perm.sign σ = 1
  let O := (lateGrowingPerms n).filter fun σ => Equiv.Perm.sign σ = -1
  have hunion : lateGrowingPerms n = E ∪ O := by
    ext σ
    simp only [E, O, Finset.mem_union, Finset.mem_filter]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hdisj : Disjoint E O := Finset.disjoint_left.mpr fun σ h1 h2 => by
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2
    exact absurd (congrArg Units.val e2) (by norm_num)
  have hsE : ∑ σ ∈ E, (Equiv.Perm.sign σ : ℤ) = (E.card : ℤ) := by
    have : ∀ σ ∈ E, (Equiv.Perm.sign σ : ℤ) = 1 := fun σ h => by
      rw [(Finset.mem_filter.mp h).2]; rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsO : ∑ σ ∈ O, (Equiv.Perm.sign σ : ℤ) = -(O.card : ℤ) := by
    have : ∀ σ ∈ O, (Equiv.Perm.sign σ : ℤ) = -1 := fun σ h => by
      rw [(Finset.mem_filter.mp h).2]; rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  conv_rhs => rw [hunion, Finset.sum_union hdisj, hsE, hsO]
  ring

/-- Universal signed floor-product identity on `Φ_n`: for every `n ≥ 1`,
`∑_{σ ∈ Φ_n} sign(σ) ∏_{k=1}^{2n-1} ⌊E_k(σ) / n⌋ = (-1)^{n-1}`. -/
theorem lateGrowing_signed_floor_prod {n : ℕ} (hn : 1 ≤ n) :
    (∑ σ ∈ lateGrowingPerms n, (Equiv.Perm.sign σ : ℤ) *
      ∏ k ∈ Finset.Icc 1 (2 * n - 1), ((lateExcess n σ k / n : ℕ) : ℤ)) =
    (-1 : ℤ) ^ (n - 1) := by
  simpa [zsmul_eq_mul] using
    signedSum_lateGrowing_prod_quotient (R := ℤ) hn (fun _ u => (u : ℤ))

/-! ## Section 5: Resolution of the OEIS A392714 p-adic valuation conjecture -/

private theorem lateExcess_le_half {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (2 * n)))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (2 * n - 1)) :
    2 * lateExcess n σ k ≤ n * (n + 1) := by
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
  let S : Finset (Fin (2 * n)) := Finset.univ.filter fun j => j.1 < k
  have hS_card : S.card = k := by
    refine (Finset.card_bij (fun j (_ : j ∈ S) => j.1)
      (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun i hi => ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)).trans
      (Finset.card_range k)
  let emb : Fin k → ℕ := fun i => (2 * n - 1) - (σ (⟨i.1, by omega⟩ : Fin (2 * n)).rev).1
  have hemb_inj : Function.Injective emb := by
    intro i₁ i₂ h
    have h1 := (σ (⟨i₁.1, by omega⟩ : Fin (2 * n)).rev).2
    have h2 := (σ (⟨i₂.1, by omega⟩ : Fin (2 * n)).rev).2
    have hv : (σ (⟨i₁.1, by omega⟩ : Fin (2 * n)).rev).1 =
        (σ (⟨i₂.1, by omega⟩ : Fin (2 * n)).rev).1 := by dsimp [emb] at h; omega
    have hrev := Fin.rev_injective (σ.injective (Fin.ext hv))
    exact Fin.ext (by simpa using congrArg Fin.val hrev)
  have hcomp_ge : ∑ r ∈ Finset.range k, r ≤ ∑ i : Fin k, emb i :=
    (inj_sum_ge_and_eq_iff hemb_inj).1
  have hrev_eq : revStepSum n σ k + ∑ i : Fin k, emb i = k * (2 * n - 1) := by
    have hrs : revStepSum n σ k =
        ∑ i : Fin k, (σ (⟨i.1, by omega⟩ : Fin (2 * n)).rev).1 := by
      simp only [revStepSum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hrs, ← Finset.sum_add_distrib]
    have hadd : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (σ (⟨i.1, by omega⟩ : Fin (2 * n)).rev).1 + emb i = 2 * n - 1 := by
      intro i _
      have := (σ (⟨i.1, by omega⟩ : Fin (2 * n)).rev).2
      dsimp [emb]; omega
    rw [Finset.sum_congr rfl hadd, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hr2 := sum_range_eq k
  have hrev_le : 2 * revStepSum n σ k + k * (k - 1) ≤ 2 * k * (2 * n - 1) := by
    have hmul : 2 * (revStepSum n σ k + ∑ i : Fin k, emb i) = 2 * k * (2 * n - 1) := by
      rw [hrev_eq]; ring
    omega
  have hle_z : (2 * (lateExcess n σ k : ℤ)) ≤ (n : ℤ) * ((n : ℤ) + 1) := by
    by_cases hge : (k - 1) * n ≤ revStepSum n σ k
    · have hle_nat : (lateExcess n σ k : ℤ) =
          (revStepSum n σ k : ℤ) - ((k - 1 : ℕ) : ℤ) * (n : ℤ) := by
        rw [lateExcess, Nat.cast_sub hge, Nat.cast_mul]
      have hk1z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have h2nz : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
      have hrev_z : 2 * (revStepSum n σ k : ℤ) + (k : ℤ) * ((k : ℤ) - 1) ≤
          2 * (k : ℤ) * (2 * (n : ℤ) - 1) := by
        have h : ((2 * revStepSum n σ k + k * (k - 1) : ℕ) : ℤ) ≤
            ((2 * k * (2 * n - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hrev_le
        push_cast at h
        rw [hk1z, h2nz] at h
        exact h
      rw [hle_nat, hk1z]
      have hquad : 0 ≤ ((k : ℤ) - (n : ℤ)) * ((k : ℤ) - ((n : ℤ) - 1)) := by
        by_cases hkn : k ≤ n - 1
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      nlinarith
    · have h0 : lateExcess n σ k = 0 := by rw [lateExcess]; omega
      rw [h0]; positivity
  exact_mod_cast hle_z

private theorem lateExcess_lt_sq {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (2 * n)))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (2 * n - 1)) :
    lateExcess n σ k < n * n := by
  have h := lateExcess_le_half (by omega) σ hk
  nlinarith

private theorem descFactorial_prime_wilson {p E : ℕ} (hp : p.Prime)
    (hge : p ≤ E) (hlt : E < p * p) :
    p ∣ E.descFactorial p ∧
      ((E.descFactorial p / p : ℕ) : ZMod p) = -((E / p : ℕ) : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let q := E / p
  let r := E % p
  have hE : p * q + r = E := Nat.div_add_mod E p
  have hr : r < p := Nat.mod_lt E hp.pos
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hqp : q < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
  let I : Finset ℕ := Finset.Icc (E + 1 - p) E
  have hdesc : E.descFactorial p = ∏ x ∈ I, x := by
    rw [Nat.descFactorial_eq_prod_range]
    refine Finset.prod_bij (fun i _ => E - i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; have := Finset.mem_range.mp hi; rw [Finset.mem_Icc]; omega
    · intro i₁ hi₁ i₂ hi₂ h
      have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega
    · intro x hx
      rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
      exact ⟨E - x, Finset.mem_range.mpr (by omega), by omega⟩
  have hpq_mem : p * q ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsplit : E.descFactorial p = p * (q * ∏ x ∈ I.erase (p * q), x) := by
    rw [hdesc, ← Finset.mul_prod_erase I (fun x => x) hpq_mem]
    ring
  refine ⟨⟨q * ∏ x ∈ I.erase (p * q), x, hsplit⟩, ?_⟩
  rw [hsplit, Nat.mul_div_cancel_left _ hp.pos, Nat.cast_mul, Nat.cast_prod]
  have hprod_wilson : ∏ x ∈ I.erase (p * q), (x : ZMod p) = -1 := by
    have hbij : ∏ x ∈ I.erase (p * q), (x : ZMod p) =
        ∏ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p) := by
      refine Finset.prod_bij (fun x _ => x % p) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxne, hxI⟩
        rcases Finset.mem_Icc.mp hxI with ⟨hx1, hx2⟩
        have hltp : x % p < p := Nat.mod_lt x hp.pos
        have hne0 : x % p ≠ 0 := by
          intro h0
          rcases Nat.dvd_of_mod_eq_zero h0 with ⟨t, rfl⟩
          apply hxne
          have h1 : p * (q - 1) < p * t := by
            have : p * (q - 1) = p * q - p := by rw [Nat.mul_sub_left_distrib, mul_one]
            omega
          have h2 : p * t < p * (q + 1) := by
            have : p * (q + 1) = p * q + p := by ring
            omega
          have ht1 : q - 1 < t := lt_of_mul_lt_mul_left' h1
          have ht2 : t < q + 1 := lt_of_mul_lt_mul_left' h2
          have htq : t = q := by omega
          rw [htq]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro x₁ hx₁ x₂ hx₂ hmod
        have h1 := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hx₁)
        have h2 := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hx₂)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have hdvd : p ∣ x₂ - x₁ := (Nat.modEq_iff_dvd' hlt'.le).mp hmod
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        · have hdvd : p ∣ x₁ - x₂ := (Nat.modEq_iff_dvd' hgt'.le).mp hmod.symm
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
      · intro a ha
        rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
        let x : ℕ := if a ≤ r then p * q + a else p * (q - 1) + a
        have hx_mod : x % p = a := by
          by_cases har : a ≤ r
          · simp only [x, if_pos har, Nat.mul_add_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
          · simp only [x, if_neg har, Nat.mul_add_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
        have hx_mem : x ∈ I.erase (p * q) := by
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_Icc.mpr ?_⟩
          · rw [h, Nat.mul_mod_right] at hx_mod; omega
          · have hpq1 : p * (q - 1) = p * q - p := by rw [Nat.mul_sub_left_distrib, mul_one]
            by_cases har : a ≤ r
            · simp only [x, if_pos har]; omega
            · simp only [x, if_neg har]; omega
        exact ⟨x, hx_mem, hx_mod⟩
      · intro x _
        rw [← ZMod.natCast_mod x p]
    have hfac : ∏ a ∈ Finset.Icc 1 (p - 1), a = (p - 1).factorial := by
      have : ∀ m : ℕ, ∏ a ∈ Finset.Icc 1 m, a = m.factorial := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hins, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
      exact this (p - 1)
    rw [hbij, ← Nat.cast_prod, hfac, ZMod.wilsons_lemma]
  rw [hprod_wilson, mul_neg_one]

private theorem lateGrowingRawSum_prime_wilson {p : ℕ} (hp : p.Prime) :
    ((p : ℤ) ^ (2 * p - 1)) ∣ lateGrowingRawSum p ∧
      (((lateGrowingRawSum p / ((p : ℤ) ^ (2 * p - 1)) : ℤ)) : ZMod p) = (-1 : ZMod p) ^ p := by
  have hp2 : 2 ≤ p := hp.two_le
  let I := Finset.Icc 1 (2 * p - 1)
  have hI_card : I.card = 2 * p - 1 := by simp [I]
  have hterm : ∀ σ ∈ lateGrowingPerms p,
      ∃ u : ℕ,
        (∏ k ∈ I, (lateExcess p σ k).descFactorial p) = p ^ (2 * p - 1) * u ∧
        (u : ZMod p) = (-1 : ZMod p) ^ (2 * p - 1) *
          ∏ k ∈ I, ((lateExcess p σ k / p : ℕ) : ZMod p) := by
    intro σ hσ
    have hk : ∀ k ∈ I, p ∣ (lateExcess p σ k).descFactorial p ∧
        (((lateExcess p σ k).descFactorial p / p : ℕ) : ZMod p) =
          -((lateExcess p σ k / p : ℕ) : ZMod p) := fun k hkI =>
      descFactorial_prime_wilson hp (((mem_lateGrowingPerms_iff p σ).mp hσ).2 k hkI)
        (lateExcess_lt_sq hp2 σ hkI)
    refine ⟨∏ k ∈ I, ((lateExcess p σ k).descFactorial p / p), ?_, ?_⟩
    · rw [← hI_card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k hkI => (Nat.mul_div_cancel' (hk k hkI).1).symm
    · rw [Nat.cast_prod]
      have hrw : ∀ k ∈ I, (((lateExcess p σ k).descFactorial p / p : ℕ) : ZMod p) =
          (-1 : ZMod p) * ((lateExcess p σ k / p : ℕ) : ZMod p) := fun k hkI => by
        rw [(hk k hkI).2]; ring
      rw [Finset.prod_congr rfl hrw, Finset.prod_mul_distrib, Finset.prod_const, hI_card]
  choose u hu_eq hu_mod using fun σ : {σ // σ ∈ lateGrowingPerms p} => hterm σ.1 σ.2
  let R : ℤ := ∑ σ ∈ (lateGrowingPerms p).attach, (Equiv.Perm.sign σ.1 : ℤ) * (u σ : ℤ)
  have hraw : lateGrowingRawSum p = ((p : ℤ) ^ (2 * p - 1)) * R := by
    rw [lateGrowingRawSum, ← Finset.sum_attach, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have he := congrArg (fun m : ℕ => (m : ℤ)) (hu_eq σ)
    simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] at he
    rw [he]
    ring
  refine ⟨⟨R, hraw⟩, ?_⟩
  have hpp_ne : ((p : ℤ) ^ (2 * p - 1)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [hraw, Int.mul_ediv_cancel_left R hpp_ne]
  simp only [R, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  simp_rw [hu_mod, ← mul_assoc, mul_comm ((Equiv.Perm.sign _ : ℤ) : ZMod p)
    ((-1 : ZMod p) ^ (2 * p - 1)), mul_assoc]
  rw [← Finset.mul_sum, Finset.sum_attach (lateGrowingPerms p)
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ZMod p) *
      ∏ k ∈ I, ((lateExcess p σ k / p : ℕ) : ZMod p))]
  have hfloor := congrArg (fun z : ℤ => (z : ZMod p))
    (lateGrowing_signed_floor_prod (n := p) (by omega))
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Int.cast_pow,
    Int.cast_neg, Int.cast_one] at hfloor
  rw [hfloor, ← pow_add]
  have hexp : 2 * p - 1 + (p - 1) = 2 * (p - 1) + p := by omega
  rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

private theorem superfactorial_prime_wilson {p : ℕ} (hp : p.Prime) :
    p ^ p ∣ superfactorial (2 * p) ∧
      ((superfactorial (2 * p) / p ^ p : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ p * ((superfactorial p : ℕ) : ZMod p) ^ 2 ∧
      ((superfactorial p : ℕ) : ZMod p) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hsf_split : superfactorial (2 * p) =
      superfactorial p * ∏ r ∈ Finset.range p, (p + r).factorial := by
    rw [superfactorial, show 2 * p = p + p by ring, Finset.prod_range_add, ← superfactorial]
  have hupper : ∀ r : ℕ, ∃ v : ℕ, (p + r).factorial = p * v ∧
      (v : ZMod p) = (-1 : ZMod p) * (r.factorial : ZMod p) := by
    intro r
    induction r with
    | zero =>
      refine ⟨(p - 1).factorial, ?_, ?_⟩
      · simpa using (Nat.mul_factorial_pred hp.ne_zero).symm
      · simp [ZMod.wilsons_lemma]
    | succ r ih =>
      rcases ih with ⟨v, hv, hvm⟩
      refine ⟨v * (p + (r + 1)), ?_, ?_⟩
      · rw [show p + (r + 1) = (p + r) + 1 by ring, Nat.factorial_succ, hv]; ring
      · rw [Nat.cast_mul, hvm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          ZMod.natCast_self, zero_add]
        ring
  choose v hv hvm using hupper
  have hprod_up : ∏ r ∈ Finset.range p, (p + r).factorial =
      p ^ p * ∏ r ∈ Finset.range p, v r := by
    simp_rw [hv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hfull : superfactorial (2 * p) = p ^ p * (superfactorial p * ∏ r ∈ Finset.range p, v r) := by
    rw [hsf_split, hprod_up]; ring
  refine ⟨⟨_, hfull⟩, ?_, ?_⟩
  · rw [hfull, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos), Nat.cast_mul, Nat.cast_prod]
    simp_rw [hvm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Nat.cast_prod,
      ← superfactorial]
    ring
  · rw [superfactorial, Nat.cast_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    have hkp : k < p := Finset.mem_range.mp hk
    intro h0
    have hdvd : p ∣ k.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hndvd : ∀ m : ℕ, m < p → ¬ p ∣ m.factorial := by
      intro m
      induction m with
      | zero => intro _ hd; exact hp.not_dvd_one hd
      | succ m ih =>
        intro hmp hd
        rw [Nat.factorial_succ] at hd
        rcases hp.dvd_mul.mp hd with h1 | h2
        · exact Nat.not_le_of_lt hmp (Nat.le_of_dvd (Nat.succ_pos m) h1)
        · exact ih (Nat.lt_of_succ_lt hmp) h2
    exact hndvd k hkp hdvd

/-- **Exact leading `p`-adic residue and divisibility of `a(p)`**: for every prime `p`,
`p^{p-1} ∣ oeisA392714 p`, `¬ (p^p ∣ oeisA392714 p)`, and the leading `p`-adic digit satisfies
`(oeisA392714 p / p^{p-1}) * (∏_{r=0}^{p-1} r!)^2 ≡ 1 [MOD p]`. -/
theorem oeisA392714_prime_dvd_and_leading_modEq {p : ℕ} (hp : p.Prime) :
    p ^ (p - 1) ∣ oeisA392714 p ∧
      ¬ p ^ p ∣ oeisA392714 p ∧
      (oeisA392714 p / p ^ (p - 1)) * superfactorial p ^ 2 ≡ 1 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  rcases lateGrowingRawSum_prime_wilson hp with ⟨hdvd_raw, hmod_raw⟩
  rcases superfactorial_prime_wilson hp with ⟨hdvd_sf, hmod_sf, hsf_nz⟩
  have hraw_pos : 0 ≤ lateGrowingRawSum p := by
    rw [← oeisA392714_mul_superfactorial_eq_lateGrowingRawSum hp.one_le]
    positivity
  set W₀ : ℕ := superfactorial (2 * p) / p ^ p
  have hW : superfactorial (2 * p) = p ^ p * W₀ := (Nat.mul_div_cancel' hdvd_sf).symm
  set Rz : ℤ := lateGrowingRawSum p / ((p : ℤ) ^ (2 * p - 1))
  have hRz_eq : lateGrowingRawSum p = ((p : ℤ) ^ (2 * p - 1)) * Rz :=
    (Int.mul_ediv_cancel' hdvd_raw).symm
  have hRz_nn : 0 ≤ Rz :=
    nonneg_of_mul_nonneg_right (hRz_eq ▸ hraw_pos) (pow_pos (Nat.cast_pos.mpr hp.pos) _)
  set R₀ : ℕ := Rz.toNat
  have hR₀_cast : (R₀ : ℤ) = Rz := Int.toNat_of_nonneg hRz_nn
  have hmain_z := oeisA392714_mul_superfactorial_eq_lateGrowingRawSum hp.one_le
  rw [hW, hRz_eq, ← hR₀_cast] at hmain_z
  have hmain_nat : oeisA392714 p * (p ^ p * W₀) = p ^ (2 * p - 1) * R₀ := by
    exact_mod_cast hmain_z
  have hcancel_pp : oeisA392714 p * W₀ = p ^ (p - 1) * R₀ := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos : 0 < p ^ p)
    have hexp : p + (p - 1) = 2 * p - 1 := by have := hp.two_le; omega
    calc p ^ p * (oeisA392714 p * W₀) = oeisA392714 p * (p ^ p * W₀) := by ring
      _ = p ^ (2 * p - 1) * R₀ := hmain_nat
      _ = p ^ p * (p ^ (p - 1) * R₀) := by rw [← hexp, pow_add, mul_assoc]
  have hW₀_nz : (W₀ : ZMod p) ≠ 0 := by
    rw [hmod_sf]
    refine mul_ne_zero ?_ (pow_ne_zero 2 hsf_nz)
    exact pow_ne_zero p (neg_ne_zero.mpr one_ne_zero)
  have hcop : (p ^ (p - 1)).Coprime W₀ := by
    refine Nat.Coprime.pow_left (p - 1) (hp.coprime_iff_not_dvd.mpr fun hd => ?_)
    exact hW₀_nz ((ZMod.natCast_eq_zero_iff W₀ p).mpr hd)
  have hdvd_ap : p ^ (p - 1) ∣ oeisA392714 p :=
    hcop.dvd_of_dvd_mul_right ⟨R₀, hcancel_pp⟩
  set S₀ : ℕ := oeisA392714 p / p ^ (p - 1)
  have hS₀_eq : S₀ * W₀ = R₀ := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos : 0 < p ^ (p - 1))
    calc p ^ (p - 1) * (S₀ * W₀) = (p ^ (p - 1) * S₀) * W₀ := by ring
      _ = oeisA392714 p * W₀ := by rw [Nat.mul_div_cancel' hdvd_ap]
      _ = p ^ (p - 1) * R₀ := hcancel_pp
  have hR₀_mod : (R₀ : ZMod p) = (-1 : ZMod p) ^ p := by
    have : ((R₀ : ℤ) : ZMod p) = (-1 : ZMod p) ^ p := by rw [hR₀_cast]; exact hmod_raw
    simpa using this
  have hlead_zmod : (S₀ : ZMod p) * (superfactorial p : ZMod p) ^ 2 = 1 := by
    have hz := congrArg (fun m : ℕ => (m : ZMod p)) hS₀_eq
    rw [Nat.cast_mul, hmod_sf, hR₀_mod] at hz
    have hmul := congrArg ((-1 : ZMod p) ^ p * ·) hz
    have h2p : (-1 : ZMod p) ^ p * (-1 : ZMod p) ^ p = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (S₀ : ZMod p) * (superfactorial p : ZMod p) ^ 2
        = ((-1 : ZMod p) ^ p * (-1 : ZMod p) ^ p) *
            ((S₀ : ZMod p) * (superfactorial p : ZMod p) ^ 2) := by rw [h2p, one_mul]
      _ = (-1 : ZMod p) ^ p *
            ((S₀ : ZMod p) * ((-1 : ZMod p) ^ p * (superfactorial p : ZMod p) ^ 2)) := by ring
      _ = (-1 : ZMod p) ^ p * (-1 : ZMod p) ^ p := hmul
      _ = 1 := h2p
  have hmodEq : S₀ * superfactorial p ^ 2 ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hlead_zmod
  have hndvd : ¬ p ^ p ∣ oeisA392714 p := by
    rintro ⟨t, ht⟩
    have hS₀_t : S₀ = p * t := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos : 0 < p ^ (p - 1))
      rw [Nat.mul_div_cancel' hdvd_ap, ht, ← mul_assoc, ← pow_succ,
        Nat.sub_add_cancel hp.one_le]
    rw [hS₀_t, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul] at hlead_zmod
    exact zero_ne_one hlead_zmod
  exact ⟨hdvd_ap, hndvd, hmodEq⟩

/-- **Resolution of the OEIS A392714 `p`-adic valuation conjecture** (Shah, 2026; Shah and
Kiselev, 2026): for every prime `p`, `v_p(a(p)) = p - 1`. -/
theorem padicValNat_oeisA392714_prime {p : ℕ} (hp : p.Prime) :
    padicValNat p (oeisA392714 p) = p - 1 := by
  rcases oeisA392714_prime_dvd_and_leading_modEq hp with ⟨hdvd, hndvd, _⟩
  have hne0 : oeisA392714 p ≠ 0 := (oeisA392714_pos hp.one_le).ne'
  have hge : p - 1 ≤ padicValNat p (oeisA392714 p) :=
    (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hne0).mp hdvd
  have hnle : ¬ p ≤ padicValNat p (oeisA392714 p) := fun h =>
    hndvd ((padicValNat_dvd_iff_le_of_ne_one hp.ne_one hne0).mpr h)
  omega

/-- Congruence modulo `p` for the normalized positive integer constant `D(p)`: for every prime `p`,
`reducedWronskianConst p ≡ 1 [MOD p]` (in particular `p ∤ D(p)`). -/
theorem reducedWronskianConst_modEq_one {p : ℕ} (hp : p.Prime) :
    reducedWronskianConst p ≡ 1 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  rcases lateGrowingRawSum_prime_wilson hp with ⟨hdvd_raw, hmod_raw⟩
  have hid_nat := oeisA392714_mul_superfactorial_eq_factorial_pow_mul_reduced hp.one_le
  have hid_z : lateGrowingRawSum p =
      ((p.factorial : ℤ) ^ (2 * p - 1)) * (reducedWronskianConst p : ℤ) := by
    rw [← oeisA392714_mul_superfactorial_eq_lateGrowingRawSum hp.one_le]
    exact_mod_cast hid_nat
  have hpfac : (p.factorial : ℤ) = (p : ℤ) * ((p - 1).factorial : ℤ) := by
    exact_mod_cast (Nat.mul_factorial_pred hp.ne_zero).symm
  rw [hpfac, mul_pow, mul_assoc] at hid_z
  have hpp_ne : ((p : ℤ) ^ (2 * p - 1)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hq : lateGrowingRawSum p / ((p : ℤ) ^ (2 * p - 1)) =
      (((p - 1).factorial : ℤ) ^ (2 * p - 1)) * (reducedWronskianConst p : ℤ) := by
    rw [hid_z, Int.mul_ediv_cancel_left _ hpp_ne]
  rw [hq] at hmod_raw
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.wilsons_lemma] at hmod_raw
  have hodd : (-1 : ZMod p) ^ (2 * p - 1) = -1 := by
    have : 2 * p - 1 = 2 * (p - 1) + 1 := by have := hp.two_le; omega
    rw [this, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hodd, neg_one_mul] at hmod_raw
  have hval : (reducedWronskianConst p : ZMod p) = 1 := by
    have h1 : (reducedWronskianConst p : ZMod p) = -((-1 : ZMod p) ^ p) :=
      neg_eq_iff_eq_neg.mp hmod_raw
    rcases hp.eq_two_or_odd with rfl | hodd_p
    · rw [h1]; rfl
    · rw [h1, (Nat.odd_iff.mpr hodd_p).neg_one_pow, neg_neg]
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using hval

private theorem sum_filter3_pow (d : ℕ) :
    (-1 : ℤ) ^ (d + 1) + 1 ^ (d + 1) = if Even (d + 1) then 2 else 0 := by
  rw [one_pow]
  by_cases h : Even (d + 1)
  · rw [if_pos h, h.neg_one_pow]; norm_num
  · rw [if_neg h, (Nat.not_even_iff_odd.mp h).neg_one_pow]; norm_num

private def rootWt3 (a b c d e : ℤ) : ℤ :=
  (a + b) * (b + c) * (c + d) * (d + e) * (a + b + c) * (b + c + d) *
    (c + d + e) * (a + b + c + d) * (b + c + d + e) * (a + b + c + d + e)

private def rootWt3AE (b c d : ℤ) : ℤ :=
  let g (e : ℤ) : ℤ := rootWt3 (-1) b c d e - 2 * rootWt3 0 b c d e + rootWt3 1 b c d e
  g (-1) - 2 * g 0 + g 1

private theorem sum_piFinset5 (T : Finset ℤ) (K : ℤ → ℤ) (F : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ) :
    ∑ u ∈ (Fintype.piFinset fun _ : Fin 5 => T),
      (∏ k : Fin 5, K (u k)) * F (u 0) (u 1) (u 2) (u 3) (u 4) =
    ∑ b ∈ T, K b * ∑ c ∈ T, K c * ∑ d ∈ T, K d *
      ∑ e ∈ T, K e * ∑ a ∈ T, K a * F a b c d e := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product',
    ← Finset.sum_product']
  refine Finset.sum_bij (fun u _ => ((((u 1, u 2), u 3), u 4), u 0)) ?_ ?_ ?_ ?_
  · intro u hu
    have hm := Fintype.mem_piFinset.mp hu
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hm 1, hm 2⟩, hm 3⟩, hm 4⟩, hm 0⟩
  · intro u₁ _ u₂ _ h
    simp only [Prod.mk.injEq] at h
    ext i; fin_cases i <;> simp [h]
  · rintro ⟨⟨⟨⟨b, c⟩, d⟩, e⟩, a⟩ h
    simp only [Finset.mem_product] at h
    refine ⟨![a, b, c, d, e], Fintype.mem_piFinset.mpr fun i => ?_, by simp⟩
    fin_cases i <;> simp [h]
  · intro u _
    rw [Fin.prod_univ_five]
    ring

/-- Exact third values `a(3) = 90` and `D(3) = 400`. -/
theorem oeisA392714_three : oeisA392714 3 = 90 ∧ reducedWronskianConst 3 = 400 := by
  have hd3 : reducedWronskianConst 3 = 400 := by
    let Q : MvPolynomial (Fin 5) ℤ :=
      ∏ i : Fin 5, ∏ j : Fin 5,
        if i.1 < j.1 then
          ∑ k : Fin 5, if i.1 ≤ k.1 ∧ k.1 ≤ j.1 then MvPolynomial.X k else 0
        else 1
    have hpos5 : positiveRootProd 5 = (∏ k : Fin 5, MvPolynomial.X k) * Q := by
      rw [positiveRootProd]
      have hdiag : (∏ k : Fin 5, (MvPolynomial.X k : MvPolynomial (Fin 5) ℤ)) =
          ∏ i : Fin 5, ∏ j : Fin 5,
            if i = j then
              ∑ k : Fin 5, if i.1 ≤ k.1 ∧ k.1 ≤ j.1 then MvPolynomial.X k else 0
            else 1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_ite_eq, if_pos (Finset.mem_univ i)]
        have hiff : ∀ k : Fin 5, (i.1 ≤ k.1 ∧ k.1 ≤ i.1) ↔ k = i := fun k => by
          rw [Fin.ext_iff]; omega
        simp_rw [hiff]
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
      rw [hdiag, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases he : i = j
      · subst he; simp
      · have hne : i.1 ≠ j.1 := fun h => he (Fin.ext h)
        by_cases hlt : i.1 < j.1
        · have hle : i.1 ≤ j.1 := hlt.le
          simp [he, hlt, hle]
        · have hnle : ¬ i.1 ≤ j.1 := by omega
          simp [he, hlt, hnle]
    let μ3 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin 5 => 3
    let μ2 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin 5 => 2
    let μ1 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin 5 => 1
    have hshift : MvPolynomial.coeff μ3 (positiveRootProd 5) = MvPolynomial.coeff μ2 Q := by
      have hmon1 : (∏ k : Fin 5, (MvPolynomial.X k : MvPolynomial (Fin 5) ℤ)) =
          MvPolynomial.monomial μ1 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
        exact Finset.prod_congr rfl fun k _ => (pow_one _).symm
      have hμ3 : μ3 = μ1 + μ2 := by
        apply Finsupp.equivFunOnFinite.injective; ext k; rfl
      rw [hpos5, hmon1, hμ3, MvPolynomial.coeff_monomial_mul, one_mul]
    have hQ_homog : ∀ ν ∈ Q.support, (∑ k : Fin 5, ν k) = 10 := by
      let P : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p => p.1.1 < p.2.1
      have hQ_p : Q = ∏ p ∈ P,
          ∑ k : Fin 5, if p.1.1 ≤ k.1 ∧ k.1 ≤ p.2.1 then
            (MvPolynomial.X k : MvPolynomial (Fin 5) ℤ) else 0 := by
        dsimp only [Q]
        rw [← Fintype.prod_prod_type', ← Finset.prod_filter]
      have hcardP : P.card = 10 := by
        have hP : P = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
            (2, 3), (2, 4), (3, 4)} := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [P]
        rw [hP]; rfl
      have hlin : ∀ (p : Fin 5 × Fin 5) ν,
          ν ∈ (∑ k : Fin 5, if p.1.1 ≤ k.1 ∧ k.1 ≤ p.2.1 then
            (MvPolynomial.X k : MvPolynomial (Fin 5) ℤ) else 0).support →
          (∑ k : Fin 5, ν k) = 1 := by
        intro p ν hν
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hν) with ⟨k, _, hk⟩
        split_ifs at hk with hcond
        · rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hk
          by_cases he : Finsupp.single k 1 = ν
          · subst he; simp
          · simp [he] at hk
        · simp at hk
      have hind : ∀ (S : Finset (Fin 5 × Fin 5)) ν,
          ν ∈ (∏ p ∈ S, ∑ k : Fin 5, if p.1.1 ≤ k.1 ∧ k.1 ≤ p.2.1 then
            (MvPolynomial.X k : MvPolynomial (Fin 5) ℤ) else 0).support →
          (∑ k : Fin 5, ν k) = S.card := by
        intro S
        induction S using Finset.cons_induction with
        | empty =>
          intro ν hν
          rw [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hν
          by_cases h0 : 0 = ν
          · subst h0; simp
          · simp [h0] at hν
        | cons a S has ih =>
          intro ν hν
          rw [Finset.prod_cons] at hν
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν) with ⟨ν₁, h₁, ν₂, h₂, rfl⟩
          simp only [Finsupp.coe_add, Pi.add_apply]
          rw [Finset.sum_add_distrib, hlin a ν₁ h₁, ih ν₂ h₂, Finset.card_cons, add_comm]
      intro ν hν
      rw [hQ_p] at hν
      rw [hind P ν hν, hcardP]
    let T : Finset ℤ := {-1, 0, 1}
    let K : ℤ → ℤ := fun t => if t = 0 then -2 else 1
    have hK : ∀ d : ℕ, ∑ t ∈ T, K t * t ^ d = if 2 ≤ d ∧ Even d then 2 else 0 := by
      intro d
      have hT : T = insert (-1) (insert 0 {1}) := rfl
      rw [hT, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
        Finset.sum_singleton]
      cases d with
      | zero => simp [K]
      | succ d' =>
        simp only [K, show (-1 : ℤ) ≠ 0 by norm_num, show (1 : ℤ) ≠ 0 by norm_num, ↓reduceIte,
          one_mul, zero_pow (Nat.succ_ne_zero d'), mul_zero]
        rw [zero_add, sum_filter3_pow d']
        by_cases he : Even (d' + 1)
        · have h2 : 2 ≤ d' + 1 := by rcases he with ⟨r, hr⟩; omega
          rw [if_pos he, if_pos ⟨h2, he⟩]
        · rw [if_neg he, if_neg (fun h => he h.2)]
    let G : Finset (Fin 5 → ℤ) := Fintype.piFinset fun _ : Fin 5 => T
    have hlhs : ∑ u ∈ G, (∏ k : Fin 5, K (u k)) * MvPolynomial.eval u Q =
        32 * MvPolynomial.coeff μ2 Q := by
      have hexp : ∀ u : Fin 5 → ℤ, MvPolynomial.eval u Q =
          ∑ ν ∈ Q.support, MvPolynomial.coeff ν Q * ∏ k : Fin 5, u k ^ ν k := by
        intro u
        rw [MvPolynomial.eval_eq']
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hnu : ∀ ν ∈ Q.support,
          ∑ u ∈ G, (∏ k : Fin 5, K (u k)) *
            (MvPolynomial.coeff ν Q * ∏ k : Fin 5, u k ^ ν k) =
          if ν = μ2 then 32 * MvPolynomial.coeff μ2 Q else 0 := by
        intro ν hν
        have h1 : ∀ u ∈ G, (∏ k : Fin 5, K (u k)) *
            (MvPolynomial.coeff ν Q * ∏ k : Fin 5, u k ^ ν k) =
            MvPolynomial.coeff ν Q * ∏ k : Fin 5, (K (u k) * u k ^ ν k) := fun u _ => by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
          Finset.sum_prod_piFinset T (fun k t => K t * t ^ ν k)]
        simp_rw [hK]
        by_cases hall : ∀ k : Fin 5, 2 ≤ ν k ∧ Even (ν k)
        · have hνeq : ν = μ2 := by
            have hs : ν 0 + ν 1 + ν 2 + ν 3 + ν 4 = 10 := by
              have h := hQ_homog ν hν; rw [Fin.sum_univ_five] at h; exact h
            have h0 : 2 ≤ ν 0 := (hall 0).1; have h1' : 2 ≤ ν 1 := (hall 1).1
            have h2 : 2 ≤ ν 2 := (hall 2).1; have h3 : 2 ≤ ν 3 := (hall 3).1
            have h4 : 2 ≤ ν 4 := (hall 4).1
            have hv : ν 0 = 2 ∧ ν 1 = 2 ∧ ν 2 = 2 ∧ ν 3 = 2 ∧ ν 4 = 2 := by omega
            apply Finsupp.ext; intro k
            fin_cases k
            · exact hv.1
            · exact hv.2.1
            · exact hv.2.2.1
            · exact hv.2.2.2.1
            · exact hv.2.2.2.2
          rw [if_pos hνeq, hνeq]
          have hp2 : (∏ k : Fin 5, if 2 ≤ μ2 k ∧ Even (μ2 k) then (2 : ℤ) else 0) = 32 := by
            rw [← hνeq]; simp [hall]
          rw [hp2, mul_comm]
        · have hne : ν ≠ μ2 := fun he => hall fun k => by
            rw [he]; exact ⟨le_rfl, ⟨1, rfl⟩⟩
          rw [if_neg hne]
          have hex : ∃ k : Fin 5, ¬ (2 ≤ ν k ∧ Even (ν k)) := by
            by_contra h; exact hall fun k => by by_contra hk; exact h ⟨k, hk⟩
          rcases hex with ⟨k, hk⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk), mul_zero]
      rw [Finset.sum_congr rfl hnu, Finset.sum_ite_eq']
      by_cases hm : μ2 ∈ Q.support
      · rw [if_pos hm]
      · rw [if_neg hm, MvPolynomial.notMem_support_iff.mp hm, mul_zero]
    have hrhs : ∑ u ∈ G, (∏ k : Fin 5, K (u k)) * MvPolynomial.eval u Q = 12800 := by
      have hQ_ev : ∀ u : Fin 5 → ℤ,
          MvPolynomial.eval u Q = rootWt3 (u 0) (u 1) (u 2) (u 3) (u 4) := by
        intro u
        have hQ1 : MvPolynomial.eval u Q = ∏ i : Fin 5, ∏ j : Fin 5,
            if i.1 < j.1 then ∑ k : Fin 5, if i.1 ≤ k.1 ∧ k.1 ≤ j.1 then u k else 0
            else 1 := by
          dsimp only [Q]
          rw [map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hij : i.1 < j.1
          · rw [if_pos hij, if_pos hij, map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : i.1 ≤ k.1 ∧ k.1 ≤ j.1
            · rw [if_pos hk, if_pos hk, MvPolynomial.eval_X]
            · rw [if_neg hk, if_neg hk, map_zero]
          · simp [hij]
        rw [hQ1]
        simp only [Fin.prod_univ_five, Fin.sum_univ_five, Fin.isValue, Fin.val_zero,
          Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 from rfl,
          show (4 : Fin 5).1 = 4 from rfl]
        norm_num
        rw [rootWt3]
        ring
      have hT : ∀ f : ℤ → ℤ, ∑ x ∈ T, K x * f x = f (-1) - 2 * f 0 + f 1 := by
        intro f
        have : T = insert (-1) (insert 0 {1}) := rfl
        rw [this, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
          Finset.sum_singleton]
        simp only [K]; norm_num; ring
      have hfold : ∑ u ∈ G, (∏ k : Fin 5, K (u k)) * MvPolynomial.eval u Q =
          ∑ b ∈ T, K b * ∑ c ∈ T, K c * ∑ d ∈ T, K d * rootWt3AE b c d := by
        have h5 : ∑ u ∈ G, (∏ k : Fin 5, K (u k)) * MvPolynomial.eval u Q =
            ∑ b ∈ T, K b * ∑ c ∈ T, K c * ∑ d ∈ T, K d *
              ∑ e ∈ T, K e * ∑ a ∈ T, K a * rootWt3 a b c d e := by
          rw [Finset.sum_congr rfl fun u _ => congrArg _ (hQ_ev u)]
          exact sum_piFinset5 T K rootWt3
        rw [h5]
        refine Finset.sum_congr rfl fun b _ => congrArg (K b * ·)
          (Finset.sum_congr rfl fun c _ => congrArg (K c * ·)
            (Finset.sum_congr rfl fun d _ => congrArg (K d * ·) ?_))
        rw [Finset.sum_congr rfl fun e _ =>
          congrArg (K e * ·) (hT (fun a => rootWt3 a b c d e))]
        exact hT (fun e =>
          rootWt3 (-1) b c d e - 2 * rootWt3 0 b c d e + rootWt3 1 b c d e)
      have hbc : ∀ b c : ℤ, ∑ d ∈ T, K d * rootWt3AE b c d =
          rootWt3AE b c (-1) - 2 * rootWt3AE b c 0 + rootWt3AE b c 1 := fun b c => hT _
      have hb_val : ∀ b : ℤ, ∑ c ∈ T, K c * ∑ d ∈ T, K d * rootWt3AE b c d =
          (rootWt3AE b (-1) (-1) - 2 * rootWt3AE b (-1) 0 + rootWt3AE b (-1) 1) -
            2 * (rootWt3AE b 0 (-1) - 2 * rootWt3AE b 0 0 + rootWt3AE b 0 1) +
            (rootWt3AE b 1 (-1) - 2 * rootWt3AE b 1 0 + rootWt3AE b 1 1) := fun b => by
        rw [hT, hbc, hbc, hbc]
      have hbm1 : ∑ c ∈ T, K c * ∑ d ∈ T, K d * rootWt3AE (-1) c d = 8512 := by
        rw [hb_val]; norm_num [rootWt3AE, rootWt3]
      have hb0 : ∑ c ∈ T, K c * ∑ d ∈ T, K d * rootWt3AE 0 c d = 2112 := by
        rw [hb_val]; norm_num [rootWt3AE, rootWt3]
      have hbp1 : ∑ c ∈ T, K c * ∑ d ∈ T, K d * rootWt3AE 1 c d = 8512 := by
        rw [hb_val]; norm_num [rootWt3AE, rootWt3]
      rw [hfold, hT, hbm1, hb0, hbp1]
      norm_num
    have hc3 := (coeff_positiveRootProd_eq_reduced (n := 3) (by omega)).symm
    change (reducedWronskianConst 3 : ℤ) = MvPolynomial.coeff μ3 (positiveRootProd 5) at hc3
    rw [hshift] at hc3
    have h32 : 32 * (reducedWronskianConst 3 : ℤ) = 12800 := by
      rw [hc3, ← hlhs, hrhs]
    omega
  have ha3 : oeisA392714 3 = 90 := by
    have h := oeisA392714_mul_superfactorial_eq_factorial_pow_mul_reduced (n := 3) (by omega)
    have hsf : superfactorial (2 * 3) = 34560 := by
      rw [show 2 * 3 = 6 from rfl, superfactorial]
      iterate 6 rw [Finset.prod_range_succ]
      rw [Finset.prod_range_zero,
        show Nat.factorial 0 = 1 from rfl, show Nat.factorial 1 = 1 from rfl,
        show Nat.factorial 2 = 2 from rfl, show Nat.factorial 3 = 6 from rfl,
        show Nat.factorial 4 = 24 from rfl, show Nat.factorial 5 = 120 from rfl]
      norm_num
    have hfp : (Nat.factorial 3) ^ (2 * 3 - 1) = 7776 := by
      rw [show Nat.factorial 3 = 6 from rfl, show 2 * 3 - 1 = 5 from rfl]; norm_num
    have hmul : oeisA392714 3 * 34560 = 90 * 34560 := by
      calc oeisA392714 3 * 34560 = oeisA392714 3 * superfactorial (2 * 3) := by rw [hsf]
        _ = 90 * 34560 := by rw [h, hfp, hd3]
    exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 34560) hmul
  exact ⟨ha3, hd3⟩

end OeisA392714

end
