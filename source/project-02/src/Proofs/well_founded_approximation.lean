import Proofs.finite_sup_identities
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open scoped Classical

namespace nonnegative_congruence_sup
variable {P : Type} [has_nat_size P]

theorem size_nonincreasing_implies_well_founded {α β : Type} [has_nat_size α] [has_nat_size β] {f : α → β} (h : ∀ a, sz (f a) ≤ sz a) : admissible_growth f :=
  admissible_growth.id'.of_size_dominated h

theorem sigma_type_well_founded (p : P → Prop) {A : {π // p π} → Type} (h : uniform_measure_bound A) : uniform_measure_bound fun π => Σ' h : p π, A ⟨π, h⟩ := by
  have := h.1
  obtain ⟨B, c, m, b⟩ := h.2
  refine ⟨fun π => inferInstance, ⟨B, c, m, fun π => ?_⟩⟩
  show Nat.card _ ≤ B (sz π)
  by_cases hp : p π
  · have e : Nat.card (Σ' h : p π, A ⟨π, h⟩) = Nat.card (A ⟨π, hp⟩) :=
      Nat.card_congr ⟨fun x => x.2, fun k => ⟨hp, k⟩, fun _ => rfl, fun _ => rfl⟩
    rw [e]
    exact b ⟨π, hp⟩
  · have : IsEmpty (Σ' h : p π, A ⟨π, h⟩) := ⟨fun x => hp x.1⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem pi_type_well_founded {I : P → Type} {K : (Σ π, I π) → Type} (hI : uniform_measure_bound I) (hK : uniform_measure_bound K) :
    uniform_measure_bound fun π => ∀ i, K ⟨π, i⟩ := by
  have := hI.1
  have := hK.1
  obtain ⟨c, matrix_product_identity_implication, hc⟩ := hK.2.exists_bound_on_sigma
  refine ⟨fun π => inferInstance, (matrix_product_identity_implication.pow hI.2).weight_dominate fun π => ?_⟩
  have := Fintype.ofFinite (I π)
  rw [Nat.card_pi]
  calc ∏ i, Nat.card (K ⟨π, i⟩) ≤ ∏ _i : I π, c π := Finset.prod_le_prod' fun i _ => hc π i
    _ = c π ^ Nat.card (I π) := by rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

def solution_data_main_conjecture_and_valuation_frame (V : P → Type) (f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ) : Prop :=
  ∃ (K : P → Type) (S : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), K π → τ.k), indexed_compatible_family V K S ∧ ∀ π τ, f π τ = ⨆ k, τ.v (S π τ k)

variable {V : P → Type}

theorem solution_data_main_conjecture_and_valuation_frame.congr {f g : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h : solution_data_main_conjecture_and_valuation_frame V f) (e : ∀ π τ, g π τ = f π τ) : solution_data_main_conjecture_and_valuation_frame V g :=
  let ⟨K, S, hS, e'⟩ := h; ⟨K, S, hS, fun π τ => (e π τ).trans (e' π τ)⟩

theorem solution_data_main_conjecture_and_valuation_frame.nonneg_order_subring {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h : solution_data_main_conjecture_and_valuation_frame V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨K, S, hS, e⟩ := h
  rw [e]
  exact Real.iSup_nonneg fun k => τ.v.nonneg _

theorem solution_data_main_conjecture_and_valuation_frame.pull (ha : measurable_function_class) {P' : Type} [has_nat_size P'] {ρ : P' → P} {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h : solution_data_main_conjecture_and_valuation_frame V f)
    (t : admissible_growth ρ) : solution_data_main_conjecture_and_valuation_frame (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨K, S, hS, e⟩ := h
  refine ⟨fun π => K (ρ π), fun π => S (ρ π), ⟨hS.1.comp t, ?_⟩, fun π => e (ρ π)⟩
  exact ha.pull hS.2 (ρ := fun q : (Σ π, K (ρ π)) => (⟨ρ q.1, q.2⟩ : Σ π, K π))
    ((t.comp (admissible_growth.approx_pi .id')).of_size_dominated fun _ => le_rfl)

theorem solution_data_main_conjecture_and_valuation_frame.residue_field_morphism (ha : measurable_function_class) {f : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), τ.k} (h : polynomial_data_structure V f) : solution_data_main_conjecture_and_valuation_frame V fun π τ => τ.v (f π τ) :=
  ⟨fun _ => Unit, fun π τ (_ : Unit) => f π τ, ⟨uniform_measure_bound.const Unit, ha.pull h (admissible_growth.approx_pi .id')⟩, fun _ _ => ciSup_const.symm⟩

theorem solution_data_main_conjecture_and_valuation_frame.mul (ha : measurable_function_class) {f g : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (hf : solution_data_main_conjecture_and_valuation_frame V f) (hg : solution_data_main_conjecture_and_valuation_frame V g) :
    solution_data_main_conjecture_and_valuation_frame V fun π τ => f π τ * g π τ := by
  obtain ⟨K, S, hS, e⟩ := hf
  obtain ⟨L, T, hT, e'⟩ := hg
  refine ⟨fun π => K π × L π, fun π τ q => S π τ q.1 * T π τ q.2, ⟨hS.1.finprod_2 hT.1, ?_⟩, fun π τ => ?_⟩
  · exact ha.mul (ha.pull hS.2 (ρ := fun q : (Σ π, K π × L π) => (⟨q.1, q.2.1⟩ : Σ π, K π)) (size_nonincreasing_implies_well_founded fun _ => le_rfl))
      (ha.pull hT.2 (ρ := fun q : (Σ π, K π × L π) => (⟨q.1, q.2.2⟩ : Σ π, L π)) (size_nonincreasing_implies_well_founded fun _ => le_rfl))
  · have := hS.1.1 π
    have := hT.1.1 π
    dsimp only
    rw [e, e', ← sup_mul_distributes _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _]
    simp only [map_mul]

theorem solution_data_main_conjecture_and_valuation_frame.max (ha : measurable_function_class) {f g : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (hf : solution_data_main_conjecture_and_valuation_frame V f) (hg : solution_data_main_conjecture_and_valuation_frame V g) :
    solution_data_main_conjecture_and_valuation_frame V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨K, S, hS, e⟩ := hf
  obtain ⟨L, T, hT, e'⟩ := hg
  refine ⟨fun π => K π ⊕ L π, fun π τ => Sum.elim (S π τ) (T π τ), ⟨hS.1.growth_bound_finset_sum hT.1, ?_⟩, fun π τ => ?_⟩
  · refine ha.elim (V := fun q : (Σ π, K π ⊕ L π) => V q.1) (I := fun q => K q.1) (J := fun q => L q.1)
      (f := fun q τ x => Sum.elim (S q.1 τ) (T q.1 τ) x) (fun q => q.2) ?_ ?_
    · intro P' _ ρ t i
      exact ha.pull hS.2 (ρ := fun π => (⟨(ρ π).1, i π⟩ : Σ π, K π)) (t.of_size_dominated fun _ => le_rfl)
    · intro P' _ ρ t i
      exact ha.pull hT.2 (ρ := fun π => (⟨(ρ π).1, i π⟩ : Σ π, L π)) (t.of_size_dominated fun _ => le_rfl)
  · have := hS.1.1 π
    have := hT.1.1 π
    have h : ∀ x, τ.v (Sum.elim (S π τ) (T π τ) x) =
        Sum.elim (fun k => τ.v (S π τ k)) (fun l => τ.v (T π τ l)) x := fun x => by cases x <;> rfl
    dsimp only
    rw [iSup_congr h, sup_sum_of_nonneg _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _, e, e']

theorem solution_data_main_conjecture_and_valuation_frame.sup_2 (ha : measurable_function_class) {I : P → Type} {F : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → I π → ℝ} (hI : uniform_measure_bound I)
    (h : solution_data_main_conjecture_and_valuation_frame (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : solution_data_main_conjecture_and_valuation_frame V fun π τ => ⨆ i, F π τ i := by
  obtain ⟨K, S, hS, e⟩ := h
  refine ⟨fun π => Σ i, K ⟨π, i⟩, fun π τ q => S ⟨π, q.1⟩ τ q.2,
    ⟨hI.approx_pi (I := fun a j => K ⟨a, j⟩) hS.1, ?_⟩, fun π τ => ?_⟩
  · exact ha.pull hS.2 (ρ := fun q : (Σ π, Σ i, K ⟨π, i⟩) => (⟨⟨q.1, q.2.1⟩, q.2.2⟩ : Σ p, K p))
      (size_nonincreasing_implies_well_founded fun _ => le_rfl)
  · have := hI.1 π
    have := fun i => hS.1.1 ⟨π, i⟩
    dsimp only
    rw [sup_sigma_of_nonneg (fun i k => τ.v (S ⟨π, i⟩ τ k)) fun _ _ => τ.v.nonneg _]
    exact iSup_congr fun i => e ⟨π, i⟩ τ

theorem solution_data_main_conjecture_and_valuation_frame.finprod_2 (ha : measurable_function_class) {I : P → Type} {F : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → I π → ℝ} (hI : uniform_measure_bound I)
    (h : solution_data_main_conjecture_and_valuation_frame (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    solution_data_main_conjecture_and_valuation_frame V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨K, S, hS, e⟩ := h
  have hI' : uniform_measure_bound fun π => {i // i ∈ s π} := hI.subtype_bounded fun π i => i ∈ s π
  have hK' : uniform_measure_bound fun p : (Σ π, {i // i ∈ s π}) => K ⟨p.1, p.2.1⟩ :=
    hS.1.comp ((admissible_growth.approx_pi .id').sigma_mk fun p => p.2.1)
  refine ⟨fun π => ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩, fun π τ g => ∏ i, S ⟨π, i.1⟩ τ (g i),
    ⟨pi_type_well_founded (K := fun p => K ⟨p.1, p.2.1⟩) hI' hK', ?_⟩, fun π τ => ?_⟩
  · refine ha.prod (V := fun q : (Σ π, ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩) => V q.1)
      (I := fun q => {i // i ∈ s q.1}) (S := fun q τ i => S ⟨q.1, i.1⟩ τ (q.2 i)) ⟨hI'.comp (admissible_growth.approx_pi .id'), ?_⟩
    exact ha.pull hS.2 (ρ := fun r : (Σ q : (Σ π, ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩), {i // i ∈ s q.1}) =>
      (⟨⟨r.1.1, r.2.1⟩, r.1.2 r.2⟩ : Σ p, K p)) (size_nonincreasing_implies_well_founded fun _ => le_rfl)
  · have := hI.1 π
    have := fun i => hS.1.1 ⟨π, i⟩
    dsimp only
    simp only [map_prod]
    rw [sup_prod_equals_prod_sup (fun (i : {i // i ∈ s π}) k => τ.v (S ⟨π, i.1⟩ τ k)) fun _ _ => τ.v.nonneg _]
    exact (Finset.prod_coe_sort (s π) (fun i => F π τ i)).symm.trans
      (Finset.prod_congr rfl fun i _ => e ⟨π, i.1⟩ τ)

theorem solution_data_main_conjecture_and_valuation_frame.cases (ha : measurable_function_class) {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (p : P → Prop)
    (h₁ : solution_data_main_conjecture_and_valuation_frame (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : solution_data_main_conjecture_and_valuation_frame (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : solution_data_main_conjecture_and_valuation_frame V f := by
  obtain ⟨K₁, S₁, hS₁, e₁⟩ := h₁
  obtain ⟨K₂, S₂, hS₂, e₂⟩ := h₂
  refine ⟨fun π => (Σ' h : p π, K₁ ⟨π, h⟩) ⊕ (Σ' h : ¬p π, K₂ ⟨π, h⟩),
    fun π τ => Sum.elim (fun x => S₁ ⟨π, x.1⟩ τ x.2) (fun x => S₂ ⟨π, x.1⟩ τ x.2),
    ⟨(sigma_type_well_founded p hS₁.1).growth_bound_finset_sum (sigma_type_well_founded (fun π => ¬p π) hS₂.1), ?_⟩, fun π τ => ?_⟩
  · refine ha.elim (V := fun q : (Σ π, (Σ' h : p π, K₁ ⟨π, h⟩) ⊕ (Σ' h : ¬p π, K₂ ⟨π, h⟩)) => V q.1)
      (I := fun q => Σ' h : p q.1, K₁ ⟨q.1, h⟩) (J := fun q => Σ' h : ¬p q.1, K₂ ⟨q.1, h⟩)
      (f := fun q τ x => Sum.elim (fun x => S₁ ⟨q.1, x.1⟩ τ x.2) (fun x => S₂ ⟨q.1, x.1⟩ τ x.2) x)
      (fun q => q.2) ?_ ?_
    · intro P' _ ρ t i
      exact ha.pull hS₁.2 (ρ := fun π => (⟨⟨(ρ π).1, (i π).1⟩, (i π).2⟩ : Σ q, K₁ q)) (t.of_size_dominated fun _ => le_rfl)
    · intro P' _ ρ t i
      exact ha.pull hS₂.2 (ρ := fun π => (⟨⟨(ρ π).1, (i π).1⟩, (i π).2⟩ : Σ q, K₂ q)) (t.of_size_dominated fun _ => le_rfl)
  · have := fun h => hS₁.1.1 ⟨π, h⟩
    have := fun h => hS₂.1.1 ⟨π, h⟩
    have hx : ∀ x, τ.v (Sum.elim (fun x => S₁ ⟨π, x.1⟩ τ x.2) (fun x => S₂ ⟨π, x.1⟩ τ x.2) x) =
        Sum.elim (fun x : (Σ' h : p π, K₁ ⟨π, h⟩) => τ.v (S₁ ⟨π, x.1⟩ τ x.2))
          (fun x : (Σ' h : ¬p π, K₂ ⟨π, h⟩) => τ.v (S₂ ⟨π, x.1⟩ τ x.2)) x := fun x => by cases x <;> rfl
    rw [iSup_congr hx, sup_sum_of_nonneg _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _]
    by_cases hp : p π
    · rw [sup_bsigma_true (fun h k => τ.v (S₁ ⟨π, h⟩ τ k)) (fun _ _ => τ.v.nonneg _) hp,
        sup_bsigma_false (fun h k => τ.v (S₂ ⟨π, h⟩ τ k)) (fun h => h hp),
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _)]
      exact e₁ ⟨π, hp⟩ τ
    · rw [sup_bsigma_false (fun h k => τ.v (S₁ ⟨π, h⟩ τ k)) hp,
        sup_bsigma_true (fun h k => τ.v (S₂ ⟨π, h⟩ τ k)) (fun _ _ => τ.v.nonneg _) hp,
        max_eq_right (Real.iSup_nonneg fun _ => τ.v.nonneg _)]
      exact e₂ ⟨π, hp⟩ τ

end nonnegative_congruence_sup
end bounded_height_framework.algebraic_independence_bounding
