module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Mathoverflow280307

universe u

open CategoryTheory

def UpperTriangular (K : Type u) [Field K] (n : ℕ) :
    Subalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {M : Matrix (Fin n) (Fin n) K | ∀ i j : Fin n, j < i → M i j = 0}
  mul_mem' {A B} hA hB i j hij :=
    Finset.sum_eq_zero (s := Finset.univ) fun k _ =>
      (lt_or_ge k i).elim
        (fun hki => (congrArg (· * B k j) (hA i k hki)).trans (zero_mul (B k j)))
        (fun hik => (congrArg (A i k * ·) (hB k j (lt_of_lt_of_le hij hik))).trans (mul_zero _))
  one_mem' _ _ hij := Matrix.one_apply_ne (ne_of_gt hij)
  add_mem' hA hB i j hij := (congrArg₂ (· + ·) (hA i j hij) (hB i j hij)).trans (add_zero 0)
  zero_mem' _ _ _ := rfl
  algebraMap_mem' c _ _ hij := Matrix.diagonal_apply_ne (fun _ => c) (ne_of_gt hij)

abbrev NakayamaAlgebra (K : Type u) [Field K] (n l : ℕ) : Type u :=
  UpperTriangular K n ⧸ (Ring.jacobson (UpperTriangular K n)) ^ l

noncomputable def globalDim (R : Type u) [Ring R] : ℕ :=
  sInf {g : ℕ | ∀ M : ModuleCat.{u} R, HasProjectiveDimensionLE M g}

def IsIndecomposableModule (R : Type u) [Ring R] (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧
    ∀ (P Q : Type u) [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q],
      Nonempty ((P × Q) ≃ₗ[R] M) → Subsingleton P ∨ Subsingleton Q

def IsBasicWithSummands (R : Type u) [Ring R] (m : ℕ) (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ S : Fin m → ModuleCat.{u} R,
    (∀ i : Fin m, Module.Finite R (S i) ∧ IsIndecomposableModule R (S i)) ∧
    (∀ i j : Fin m, i ≠ j → IsEmpty ((S i : Type u) ≃ₗ[R] (S j : Type u))) ∧
    Nonempty (((i : Fin m) → (S i : Type u)) ≃ₗ[R] M)

def IsBasicModule (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∃ m : ℕ, IsBasicWithSummands R m M

def IsGeneralisedTilting (K : Type u) [Field K] (n l : ℕ)
    (M : ModuleCat.{u} (NakayamaAlgebra K n l)) : Prop :=
  IsBasicWithSummands (NakayamaAlgebra K n l) n M ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ globalDim (NakayamaAlgebra K n l) →
      Subsingleton (Abelian.Ext.{u} M M i)

def tiltingSetoid (K : Type u) [Field K] (n l : ℕ) :
    Setoid {M : ModuleCat.{u} (NakayamaAlgebra K n l) // IsGeneralisedTilting K n l M} where
  r X Y := Nonempty ((X.1 : Type u) ≃ₗ[NakayamaAlgebra K n l] (Y.1 : Type u))
  iseqv :=
    ⟨fun _ => ⟨LinearEquiv.refl _ _⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

noncomputable def b (K : Type u) [Field K] (n l : ℕ) : ℕ :=
  Nat.card (Quotient (tiltingSetoid K n l))

def IsInAdd (R : Type u) [Ring R] (M T : Type u)
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] : Prop :=
  ∃ (d : ℕ) (f : T →ₗ[R] (Fin d → M)) (g : (Fin d → M) →ₗ[R] T),
    g.comp f = LinearMap.id

def HasAddCoresolutionOfLen (R : Type u) [Ring R] (M : Type u)
    [AddCommGroup M] [Module R M] :
    ℕ → ∀ (X : Type u) [AddCommGroup X] [Module R X], Prop
  | 0, X, _, _ => IsInAdd R M X
  | m + 1, X, _, _ =>
      ∃ (T C : ModuleCat.{u} R) (f : X →ₗ[R] (T : Type u)) (p : (T : Type u) →ₗ[R] (C : Type u)),
        IsInAdd R M (T : Type u) ∧
        Function.Injective f ∧
        Function.Surjective p ∧
        p.comp f = 0 ∧
        (∀ y : (T : Type u), p y = 0 → ∃ x : X, f x = y) ∧
        HasAddCoresolutionOfLen R M m (C : Type u)

def IsMiyashitaTilting (R : Type u) [Ring R] (M : ModuleCat.{u} R) : Prop :=
  Module.Finite R M ∧
    (∃ d : ℕ, HasProjectiveDimensionLE M d) ∧
    (∀ i : ℕ, 1 ≤ i → Subsingleton (Abelian.Ext.{u} M M i)) ∧
    ∃ m : ℕ, HasAddCoresolutionOfLen R M m R

def raney (p m k : ℕ) : ℕ :=
  if k = 0 then 1 else m * Nat.choose (p * k + m) k / (p * k + m)

def catalanNumber (m : ℕ) : ℕ :=
  Nat.choose (2 * m) m / (m + 1)

def fussCatalanSeries (p : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => (raney p 1 k : ℤ)

noncomputable def tiltingGF (K : Type u) [Field K] (q : ℕ) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun s =>
    PowerSeries.mk fun r =>
      if r = 0 ∧ s = 0 then 1 else (b K (q * (r + s + 1) + r) (r + s + 1) : ℤ)

def arcCap (q r i j : ℕ) : ℕ :=
  if j ≤ r then 2 * q else if i ≤ r then 2 * q - 1 else 2 * q - 2

def ArcCompat (e₁ e₂ : ℕ × ℕ × ℕ) : Prop :=
  (e₁.1, e₁.2.1) ≠ (e₂.1, e₂.2.1) ∧
    ¬(e₁.1 < e₂.1 ∧ e₂.1 < e₁.2.1 ∧ e₁.2.1 < e₂.2.1) ∧
    ¬(e₂.1 < e₁.1 ∧ e₁.1 < e₂.2.1 ∧ e₂.2.1 < e₁.2.1) ∧
    (e₁.1 = e₂.1 → e₁.2.1 < e₂.2.1 → e₁.2.2 ≤ e₂.2.2) ∧
    (e₂.1 = e₁.1 → e₂.2.1 < e₁.2.1 → e₂.2.2 ≤ e₁.2.2) ∧
    (e₁.2.1 = e₂.2.1 → e₁.1 < e₂.1 → e₁.2.2 ≤ e₂.2.2) ∧
    (e₂.2.1 = e₁.2.1 → e₂.1 < e₁.1 → e₂.2.2 ≤ e₁.2.2) ∧
    (e₁.2.1 = e₂.1 → e₂.2.2 < e₁.2.2) ∧
    (e₂.2.1 = e₁.1 → e₁.2.2 < e₂.2.2)

def GradedNoncrossingTree (n l : ℕ) : Type :=
  {T : Finset (ℕ × ℕ × ℕ) //
    T.card = l - 1 ∧
      (∀ e ∈ T, e.1 < e.2.1 ∧ e.2.1 < l ∧ e.2.2 ≤ arcCap (n / l) (n % l) e.1 e.2.1) ∧
      ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → ArcCompat e₁ e₂}

def IsA022941 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ StrictMonoOn a (Set.Ici 1) ∧
    ∃ c : ℕ → ℕ,
      StrictMonoOn c (Set.Ici 1) ∧
      (∀ m : ℕ, 1 ≤ m → ((∃ k : ℕ, 1 ≤ k ∧ c k = m) ↔ ¬∃ k : ℕ, 1 ≤ k ∧ a k = m)) ∧
      ∀ n : ℕ, 3 ≤ n → a n = a (n - 1) + c (n - 2)

theorem globalDim_nakayamaAlgebra (K : Type u) [Field K] (n l : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) :
    (∀ M : ModuleCat.{u} (NakayamaAlgebra K n l),
      HasProjectiveDimensionLE M (globalDim (NakayamaAlgebra K n l))) ∧
    globalDim (NakayamaAlgebra K n l) =
      if l ∣ n - 1 then 2 * ((n - 1) / l) else 2 * ((n - 1) / l) + 1 := by sorry

theorem b_eq_card_gradedNoncrossingTrees (K : Type u) [Field K] (n l : ℕ)
    (hl : 2 ≤ l) (hln : l ≤ n) :
    Finite (Quotient (tiltingSetoid K n l)) ∧
    Nonempty (Quotient (tiltingSetoid K n l) ≃ GradedNoncrossingTree n l) ∧
    b K n l = Nat.card (GradedNoncrossingTree n l) := by sorry

theorem b_field_independent.{u₁, u₂} (K : Type u₁) [Field K] (L : Type u₂) [Field L]
    (n l : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) :
    b K n l = b L n l := by sorry

theorem isGeneralisedTilting_iff_isMiyashitaTilting (K : Type u) [Field K] (n l : ℕ)
    (hl : 2 ≤ l) (hln : l ≤ n) (M : ModuleCat.{u} (NakayamaAlgebra K n l)) :
    IsGeneralisedTilting K n l M ↔
      IsBasicModule (NakayamaAlgebra K n l) M ∧
        IsMiyashitaTilting (NakayamaAlgebra K n l) M := by sorry

theorem fussCatalanSeries_eq (p : ℕ) :
    fussCatalanSeries p = 1 + PowerSeries.X * fussCatalanSeries p ^ p := by sorry

theorem generatingFunction_identity (K : Type u) [Field K] (q : ℕ) (hq : 1 ≤ q) :
    (PowerSeries.X - PowerSeries.C PowerSeries.X *
        PowerSeries.C (fussCatalanSeries (2 * q + 2)) *
        PowerSeries.mk (fun s => PowerSeries.C (PowerSeries.coeff s (fussCatalanSeries (2 * q))))) *
      tiltingGF K q =
    PowerSeries.mk (fun s => PowerSeries.C (PowerSeries.coeff s (fussCatalanSeries (2 * q)))) -
      PowerSeries.C (fussCatalanSeries (2 * q + 2)) := by sorry

theorem mathoverflow_280307 (K : Type u) [Field K] (n l : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) :
    (b K n l : ℤ) =
      ∑ k ∈ Finset.range (n % l + 1),
        ((raney (2 * (n / l) + 2) k (n % l - k) *
            raney (2 * (n / l)) (k + 1) (l - n % l + k) : ℤ) -
         (raney (2 * (n / l) + 2) (k + 1) (n % l - k) *
            raney (2 * (n / l)) k (l - n % l + k) : ℤ)) := by sorry

theorem b_quasiPolynomial (l r : ℕ) (hl : 2 ≤ l) (hr : r < l) :
    ∃ P : Polynomial ℚ,
      P.natDegree = l - 1 ∧
      P.leadingCoeff = (2 * (l : ℚ)) ^ (l - 1) / (Nat.factorial l : ℚ) ∧
      ∀ (K : Type u) [Field K] (q : ℕ), 1 ≤ q →
        (b K (q * l + r) l : ℚ) = P.eval (q : ℚ) := by sorry

theorem b_fussCatalan_families (K : Type u) [Field K] (q l : ℕ) (hq : 1 ≤ q) (hl : 2 ≤ l) :
    b K (q * l) l = Nat.choose (2 * q * l) (l - 1) / l ∧
    b K (q * l + 1) l = (2 * q + 1) * Nat.choose (2 * q * l) (l - 2) / (l - 1) ∧
    (3 ≤ l → b K (q * l + l - 2) l =
      2 * q * Nat.choose (2 * (q + 1) * l - 3) (l - 2) / (l - 1)) ∧
    b K (q * l + l - 1) l = Nat.choose (2 * (q + 1) * l - 2) (l - 1) / l := by sorry

theorem b_diag_catalan (K : Type u) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    b K n n = catalanNumber n := by sorry

theorem b_two (K : Type u) [Field K] (n : ℕ) (hn : 2 ≤ n) : b K n 2 = n := by sorry

theorem b_three (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    b K n 3 = n * (2 * n - 1) / 3 := by sorry

theorem exists_isA022941 : ∃ a : ℕ → ℕ, IsA022941 a := by sorry

theorem b_three_a022941 (K : Type u) [Field K] (a : ℕ → ℕ) (ha : IsA022941 a) :
    (∀ n : ℕ, 3 ≤ n → n ≤ 10 → b K n 3 = a n) ∧
    b K 11 3 = 77 ∧ a 11 = 76 ∧ b K 11 3 ≠ a 11 := by sorry

theorem b_four (K : Type u) [Field K] (n : ℕ) (hn : 4 ≤ n) :
    b K n 4 =
      if n % 4 = 0 ∨ n % 4 = 3 then n * (n - 1) * (2 * n - 1) / 6
      else if n % 4 = 1 then (n - 1) * (n + 1) * (2 * n - 3) / 6
      else n * (n - 2) * (2 * n + 1) / 6 := by sorry

theorem b_sub_one (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    b K n (n - 1) = 3 * Nat.choose (2 * n - 2) (n - 2) / (n + 1) ∧
    b K n (n - 1) = catalanNumber n - catalanNumber (n - 1) := by sorry

theorem b_sub_two (K : Type u) [Field K] (n : ℕ) (hn : 4 ≤ n) :
    b K n (n - 2) =
      2 * (n - 3) * (17 * n ^ 2 - 48 * n + 40) * Nat.choose (2 * n - 6) (n - 3) /
        ((n - 2) * (n - 1) * n * (n + 1)) ∧
    (b K n (n - 2) : ℤ) =
      (catalanNumber n : ℤ) - 2 * (catalanNumber (n - 1) : ℤ) +
        (catalanNumber (n - 2) : ℤ) - 2 * (catalanNumber (n - 3) : ℤ) := by sorry

end Mathoverflow280307
