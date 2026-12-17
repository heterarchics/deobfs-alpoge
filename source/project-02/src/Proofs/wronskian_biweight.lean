module
public import Proofs.differential_transcendence_construction

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.bigraded_wronskian_height
open MvPolynomial NumberField Module

section section_main_3
variable {k : Type} [Field k] {r : ℕ}

def const_map_witt_vector_valuation_filtration_2 (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : MvPolynomial (Fin (r + 1)) k :=
  aeval (Sum.elim X X) p

def wronskian_pair_term (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i m : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  const_map_witt_vector_valuation_filtration_2 (pderiv (Sum.inl m) (lam i)) * const_map_witt_vector_valuation_filtration_2 (lam o) - const_map_witt_vector_valuation_filtration_2 (lam i) * const_map_witt_vector_valuation_filtration_2 (pderiv (Sum.inl m) (lam o))

def wronskian_evaluation (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ m, aeval x (wronskian_pair_term lam o i m) * D (x m)

def left_weight_one : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 1) fun _ => 0

def right_weight_one : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 0) fun _ => 1

def bi_weighted_homogeneous (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (d e : ℕ) : Prop :=
  p.IsWeightedHomogeneous left_weight_one d ∧ p.IsWeightedHomogeneous right_weight_one e

def bi_weighted_component (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k :=
  weightedHomogeneousComponent right_weight_one e (weightedHomogeneousComponent left_weight_one d p)

variable {ι₁ : Type} {m : ℕ}

def test_polynomial_construction (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (σ : Fin m → MvPolynomial (Fin (r + 1)) k) :
    (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k
  | .inl (j, b) => const_map_witt_vector_valuation_filtration_2 (law j o) ^ 2 * X b ^ (2 * g - 2 * (const_map_witt_vector_valuation_filtration_2 (law j o)).totalDegree)
  | .inr (i, l) => σ i * X l ^ (2 * g - (σ i).totalDegree)

def masked_perturbed_ratio_flat_main_constructions (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (j : ι₁) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ b, a (.inl (j, b)) * X b ^ (2 * g - 2 * (const_map_witt_vector_valuation_filtration_2 (law j o)).totalDegree)

def wronskian_sum_expression [Fintype ι₁] (g : ℕ) (o : Fin (r + 1))
    (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i l : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ j, masked_perturbed_ratio_flat_main_constructions g o law a j * wronskian_pair_term (law j) o i l


theorem diagonal_substitution_aeval_compat {k : Type} [Field k] {r : ℕ} {L : Type} [CommRing L] [Algebra k L] (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : aeval x (const_map_witt_vector_valuation_filtration_2 p) = aeval (Sum.elim x x) p := by
  unfold const_map_witt_vector_valuation_filtration_2
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun i => aeval x (Sum.elim (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) X i)) = Sum.elim x x := by
    funext s
    cases s <;> simp
  rw [h]

theorem diagonal_substitution_degree_bound {k : Type} [Field k] {r : ℕ} (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    (const_map_witt_vector_valuation_filtration_2 p).totalDegree ≤ p.totalDegree := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  unfold const_map_witt_vector_valuation_filtration_2
  rw [hh]
  exact totalDegree_rename_le _ _

theorem bi_weighted_homogeneous.num_den_homogeneous {k : Type} [Field k] {r : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    {d e : ℕ} (hp : bi_weighted_homogeneous p d e) : p.IsHomogeneous (d + e) := by
  intro α hα
  rw [← hp.1 hα, ← hp.2 hα]
  simp only [Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i _ => ?_
  cases i <;> simp [left_weight_one, right_weight_one]

theorem bi_weighted_homogeneous.diagonal_substitution_preserves_homogeneity {k : Type} [Field k] {r : ℕ}
    {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ} (hp : bi_weighted_homogeneous p d e) :
    (const_map_witt_vector_valuation_filtration_2 p).IsHomogeneous (d + e) := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  have : const_map_witt_vector_valuation_filtration_2 p = rename (Sum.elim id id) p := by
    unfold const_map_witt_vector_valuation_filtration_2
    rw [hh]
  rw [this]
  exact hp.num_den_homogeneous.rename_isHomogeneous

end section_main_3

def bounded_complexity_bigraded_wronskian_height {F τ : Type} [Field F] [NumberField F] (C : ℕ) (s : ℝ) (p : MvPolynomial τ F) : Prop :=
  p.totalDegree ≤ C ∧ p.support.card ≤ C ∧ polynomial_log_height p ≤ C * s

section Laws
variable (S : number_field_setup) {m n : ℕ}

def nonvanishing_condition_bigraded_wronskian_height (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.pointed_stalk_hom S.E, P.compatibility_condition_extension_data_boundedness y

def separation_condition_bigraded_wronskian_height {ι₁ : Type} (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) : Prop :=
  ∀ (P Q : S.G.pointed_stalk_hom S.E) x y, P.is_pull_family σ → Q.is_pull_family σ → P.compatibility_condition_extension_data_boundedness x → Q.compatibility_condition_extension_data_boundedness y →
    (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x y) (law j l)

end Laws
end valuation_height_bounds_3.derivation_height_main.bigraded_wronskian_height
