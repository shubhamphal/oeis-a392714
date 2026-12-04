module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Wilson
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
set_option maxSynthPendingDepth 3

namespace OeisA392714

noncomputable def weightedDerivComp (n : ℕ) : List (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)
  | [], f => f
  | u :: us, f => fun x => u x * iteratedDeriv n (weightedDerivComp n us f) x

noncomputable def alternatingDiffOp (n : ℕ) (w : Fin (2 * n) → ℝ → ℝ) (f : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (2 * n)), (Equiv.Perm.sign σ : ℤ) *
    weightedDerivComp n (List.ofFn fun i : Fin (2 * n) => w (σ i)) f x

noncomputable def wronskian (n : ℕ) (w : Fin (2 * n) → ℝ → ℝ) (x : ℝ) : ℝ :=
  Matrix.det fun i j : Fin (2 * n) => iteratedDeriv i.1 (w j) x

def IsWronskianConst (n m : ℕ) : Prop :=
  0 < m ∧
    ∀ (w : Fin (2 * n) → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ i : Fin (2 * n), ContDiff ℝ (⊤ : ℕ∞) (w i)) →
      ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x : ℝ, alternatingDiffOp n w f x = (m : ℝ) * wronskian n w x * iteratedDeriv n f x

def superfactorial (m : ℕ) : ℕ :=
  ∏ k ∈ Finset.range m, k.factorial

def revStepSum (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) (k : ℕ) : ℕ :=
  ∑ j : Fin (2 * n), if j.1 < k then (σ j.rev).1 else 0

def lateExcess (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) (k : ℕ) : ℕ :=
  revStepSum n σ k - (k - 1) * n

def lateGrowingPerms (n : ℕ) : Finset (Equiv.Perm (Fin (2 * n))) :=
  Finset.univ.filter fun σ =>
    (∀ i : Fin (2 * n), i.1 = 0 → (σ i).1 = 0) ∧
    ∀ k : Fin (2 * n - 1), n ≤ lateExcess n σ (k.1 + 1)

def lateGrowingRawSum (n : ℕ) : ℤ :=
  ∑ σ ∈ lateGrowingPerms n, (Equiv.Perm.sign σ : ℤ) *
    ∏ k ∈ Finset.Icc 1 (2 * n - 1), ((lateExcess n σ k).descFactorial n : ℤ)

def oeisA392714 (n : ℕ) : ℕ :=
  (lateGrowingRawSum n).toNat / superfactorial (2 * n)

def balancedIntervalChoices (n : ℕ) :
    Finset ((Fin (2 * n) × Fin (2 * n)) → Fin (2 * n - 1)) :=
  Finset.univ.filter fun c =>
    (∀ p : Fin (2 * n) × Fin (2 * n),
      (p.1.1 < p.2.1 → p.1.1 ≤ (c p).1 ∧ (c p).1 < p.2.1) ∧
      (¬ p.1.1 < p.2.1 → (c p).1 = 0)) ∧
    ∀ k : Fin (2 * n - 1),
      (Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        p.1.1 < p.2.1 ∧ c p = k).card = n

def reducedWronskianConst (n : ℕ) : ℕ :=
  (balancedIntervalChoices n).card

noncomputable def positiveRootProd (m : ℕ) : MvPolynomial (Fin m) ℤ :=
  ∏ i : Fin m, ∏ j : Fin m,
    if i.1 ≤ j.1 then
      ∑ k : Fin m, if i.1 ≤ k.1 ∧ k.1 ≤ j.1 then MvPolynomial.X k else 0
    else 1

def permPrefixSum (m : ℕ) (τ : Equiv.Perm (Fin m)) (k : ℕ) : ℕ :=
  ∑ j : Fin m, if j.1 < k then (τ j).1 + 1 else 0

noncomputable def quotientPoly (n : ℕ) : MvPolynomial (Fin (2 * n - 2)) ℤ :=
  ∑ τ : Equiv.Perm (Fin (2 * n - 1)),
    MvPolynomial.C (Equiv.Perm.sign τ : ℤ) *
      ∏ k : Fin (2 * n - 2),
        MvPolynomial.X k ^ (permPrefixSum (2 * n - 1) τ (k.1 + 1) / n)

theorem reducedWronskianConst_pos_and_coeff {n : ℕ} (hn : 1 ≤ n) :
    0 < reducedWronskianConst n ∧
      (positiveRootProd (2 * n - 1)).coeff
        (Finsupp.equivFunOnFinite.symm fun _ : Fin (2 * n - 1) => n) =
          (reducedWronskianConst n : ℤ) := by
  sorry

theorem alternatingDiffOp_eq_wronskian {n : ℕ} (hn : 1 ≤ n)
    (w : Fin (2 * n) → ℝ → ℝ) (f : ℝ → ℝ)
    (hw : ∀ i : Fin (2 * n), ContDiff ℝ (⊤ : ℕ∞) (w i))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    alternatingDiffOp n w f x =
      (oeisA392714 n : ℝ) * wronskian n w x * iteratedDeriv n f x := by
  sorry

theorem oeisA392714_mul_superfactorial_eq_lateGrowingRawSum {n : ℕ} (hn : 1 ≤ n) :
    (oeisA392714 n : ℤ) * (superfactorial (2 * n) : ℤ) = lateGrowingRawSum n := by
  sorry

theorem oeisA392714_mul_superfactorial_eq_factorial_pow_mul_reduced {n : ℕ} (hn : 1 ≤ n) :
    oeisA392714 n * superfactorial (2 * n) =
      n.factorial ^ (2 * n - 1) * reducedWronskianConst n := by
  sorry

theorem oeisA392714_pos {n : ℕ} (hn : 1 ≤ n) : 0 < oeisA392714 n := by
  sorry

theorem isWronskianConst_iff {n m : ℕ} (hn : 1 ≤ n) :
    IsWronskianConst n m ↔ m = oeisA392714 n := by
  sorry

theorem existsUnique_isWronskianConst {n : ℕ} (hn : 1 ≤ n) :
    ∃! m : ℕ, IsWronskianConst n m := by
  sorry

theorem exponential_vandermonde_identity {n : ℕ} (hn : 1 ≤ n) (v : Fin (2 * n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (2 * n)), (Equiv.Perm.sign σ : ℤ) *
      ∏ k ∈ Finset.Icc 1 (2 * n - 1),
        (∑ j : Fin (2 * n), if k ≤ j.1 then v (σ j) else 0) ^ n =
    (oeisA392714 n : ℝ) * ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  sorry

theorem factorial_pow_le_padicValNat_mul_superfactorial {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) :
    (2 * n - 1) * padicValNat q n.factorial ≤
      padicValNat q (oeisA392714 n) + padicValNat q (superfactorial (2 * n)) := by
  sorry

theorem oeisA392714_one_and_two :
    oeisA392714 1 = 1 ∧ oeisA392714 2 = 2 ∧
      reducedWronskianConst 1 = 1 ∧ reducedWronskianConst 2 = 3 := by
  sorry

theorem quotientPoly_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    quotientPoly n =
      ∏ k : Fin (2 * n - 2), (MvPolynomial.X k ^ (k.1 + 1) - MvPolynomial.X k ^ k.1) := by
  sorry

theorem signedSum_perm_quotient_fiber {n : ℕ} (hn : 1 ≤ n) (c : Fin (2 * n - 2) → ℕ) :
    (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * n - 1)) =>
        ∀ k : Fin (2 * n - 2), permPrefixSum (2 * n - 1) τ (k.1 + 1) / n = c k),
      (Equiv.Perm.sign τ : ℤ)) =
    if ∀ k : Fin (2 * n - 2), c k = k.1 ∨ c k = k.1 + 1 then
      (-1 : ℤ) ^ (∑ k : Fin (2 * n - 2), (k.1 + 1 - c k))
    else 0 := by
  sorry

theorem signedSum_lateGrowing_quotient_fiber {n : ℕ} (hn : 1 ≤ n) (q : Fin (2 * n - 1) → ℕ) :
    (∑ σ ∈ (lateGrowingPerms n).filter
        (fun σ => ∀ k : Fin (2 * n - 1), lateExcess n σ (k.1 + 1) / n = q k),
      (Equiv.Perm.sign σ : ℤ)) =
    if ∀ k : Fin (2 * n - 1), q k = 1 then (-1 : ℤ) ^ (n - 1) else 0 := by
  sorry

theorem signedSum_lateGrowing_prod_quotient {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (g : ℕ → ℕ → R) :
    (∑ σ ∈ lateGrowingPerms n, (Equiv.Perm.sign σ : ℤ) •
      ∏ k ∈ Finset.Icc 1 (2 * n - 1), g k (lateExcess n σ k / n)) =
    ((-1 : ℤ) ^ (n - 1)) • ∏ k ∈ Finset.Icc 1 (2 * n - 1), g k 1 := by
  sorry

theorem lateGrowing_even_sub_odd {n : ℕ} (hn : 1 ≤ n) :
    (∑ σ ∈ lateGrowingPerms n, (Equiv.Perm.sign σ : ℤ)) = (-1 : ℤ) ^ (n - 1) ∧
    (((lateGrowingPerms n).filter (fun σ => Equiv.Perm.sign σ = 1)).card : ℤ) -
      (((lateGrowingPerms n).filter (fun σ => Equiv.Perm.sign σ = -1)).card : ℤ) =
      (-1 : ℤ) ^ (n - 1) := by
  sorry

theorem lateGrowing_signed_floor_prod {n : ℕ} (hn : 1 ≤ n) :
    (∑ σ ∈ lateGrowingPerms n, (Equiv.Perm.sign σ : ℤ) *
      ∏ k ∈ Finset.Icc 1 (2 * n - 1), ((lateExcess n σ k / n : ℕ) : ℤ)) =
    (-1 : ℤ) ^ (n - 1) := by
  sorry

theorem oeisA392714_prime_dvd_and_leading_modEq {p : ℕ} (hp : p.Prime) :
    p ^ (p - 1) ∣ oeisA392714 p ∧
      ¬ p ^ p ∣ oeisA392714 p ∧
      (oeisA392714 p / p ^ (p - 1)) * superfactorial p ^ 2 ≡ 1 [MOD p] := by
  sorry

theorem padicValNat_oeisA392714_prime {p : ℕ} (hp : p.Prime) :
    padicValNat p (oeisA392714 p) = p - 1 := by
  sorry

theorem reducedWronskianConst_modEq_one {p : ℕ} (hp : p.Prime) :
    reducedWronskianConst p ≡ 1 [MOD p] := by
  sorry

theorem oeisA392714_three : oeisA392714 3 = 90 ∧ reducedWronskianConst 3 = 400 := by
  sorry

end OeisA392714

end
