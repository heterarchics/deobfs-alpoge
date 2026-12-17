module
public import Proofs.lattice_valuation_measure
public import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

def step_at (x : step_function_structure_entropy_decomposition_determinant L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem step_at_bot_eq_top (x : step_function_structure_entropy_decomposition_determinant L) : x.step_at ⊥ = ⊤ := rfl
@[simp] theorem step_at_coe_eq_step (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : x.step_at a = x.step a := rfl
theorem valuation_antitone_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) : Antitone x.step_at := by
  intro a b h
  induction a <;> induction b <;> simp at h ⊢
  exact x.anti h

def zero_t (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem to_set_bot_eq_univ : zero_t ⊥ = univ := by ext; simp [zero_t]
@[simp] theorem to_set_real_eq_Ici (a : ℝ) : zero_t a = Ici a := by ext; simp [zero_t]
theorem to_set_max_eq_inter (a b : WithBot ℝ) : zero_t (max a b) = zero_t a ∩ zero_t b := by ext; simp [zero_t]
theorem upper_set_measurable (a : WithBot ℝ) : MeasurableSet (zero_t a) := by
  induction a <;> simp

abbrev step_approximation_property_sieve_bilinear_intersection_axioms := WithBot ℝ × WithBot ℝ
def product_upper_set (p : step_approximation_property_sieve_bilinear_intersection_axioms) : Set (ℝ × ℝ) := zero_t p.1 ×ˢ zero_t p.2
def corner_pair (x y : step_function_structure_entropy_decomposition_determinant L) (p : step_approximation_property_sieve_bilinear_intersection_axioms) : L := x.step_at p.1 ⊓ y.step_at p.2

theorem measurableSet_valuation_ball (p : step_approximation_property_sieve_bilinear_intersection_axioms) : MeasurableSet (product_upper_set p) :=
  (upper_set_measurable _).prod (upper_set_measurable _)
theorem valuation_ball_sup_eq_inter (p q : step_approximation_property_sieve_bilinear_intersection_axioms) : product_upper_set (p ⊔ q) = product_upper_set p ∩ product_upper_set q := by
  rw [product_upper_set, product_upper_set, product_upper_set, prod_inter_prod, ← to_set_max_eq_inter, ← to_set_max_eq_inter]
  rfl
theorem real_part_eq_val (x y : step_function_structure_entropy_decomposition_determinant L) (p : step_approximation_property_sieve_bilinear_intersection_axioms) : (joint_step_measure x y).real (product_upper_set p) = val (corner_pair x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;>
    simp [product_upper_set, corner_pair, product_measure_real_univ_eq_base, lift_sum_formula, joint_measure_marginal_snd, joint_measure_marginal_fst, joint_cdf_quadrant_formula, -Ici_prod_Ici]

theorem sup_inf_product_decomposition (x y : step_function_structure_entropy_decomposition_determinant L) (s t : Finset step_approximation_property_sieve_bilinear_intersection_axioms) :
    s.sup (corner_pair x y) ⊓ t.sup (corner_pair x y) = (s ×ˢ t).sup fun q => corner_pair x y (q.1 ⊔ q.2) :=
  modular_lattice_sup_inf_identity x.valuation_antitone_orthogonal_pair_lattice_steps y.valuation_antitone_orthogonal_pair_lattice_steps s t

private theorem sup_inf_distrib (x y : step_function_structure_entropy_decomposition_determinant L) {J : Type*} (s : Finset J) (p : J → step_approximation_property_sieve_bilinear_intersection_axioms) (q : step_approximation_property_sieve_bilinear_intersection_axioms) :
    s.sup (fun j => corner_pair x y (p j)) ⊓ corner_pair x y q = s.sup fun j => corner_pair x y (p j ⊔ q) := by
  classical
  simpa [Finset.sup_image, Finset.product_singleton, Finset.sup_map, Function.comp_def] using
    sup_inf_product_decomposition x y (s.image p) {q}

private theorem union_inter_union_eq_biUnion_prod (s t : Finset step_approximation_property_sieve_bilinear_intersection_axioms) :
    (⋃ p ∈ s, product_upper_set p) ∩ (⋃ q ∈ t, product_upper_set q) = ⋃ r ∈ s ×ˢ t, product_upper_set (r.1 ⊔ r.2) := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_product, valuation_ball_sup_eq_inter, exists_prop, Prod.exists]
  aesop

theorem val_sup_eq_real_iUnion (x y : step_function_structure_entropy_decomposition_determinant L) {J : Type*} (s : Finset J) (p : J → step_approximation_property_sieve_bilinear_intersection_axioms) :
    val (s.sup fun j => corner_pair x y (p j)) = (joint_step_measure x y).real (⋃ j ∈ s, product_upper_set (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [valued_complete_lattice.val_bot]
  | insert k s hk ih =>
    have m := Finset.measurableSet_biUnion s fun j _ => measurableSet_valuation_ball (p j)
    have h₁ := valued_lattice.val_add_modular (corner_pair x y (p k)) (s.sup fun j => corner_pair x y (p j))
    have h₂ := measureReal_union_add_inter (μ := joint_step_measure x y) (s := product_upper_set (p k)) m
      (measure_ne_top _ _) (measure_ne_top _ _)
    have h₃ := ih fun j => p j ⊔ p k
    have e : product_upper_set (p k) ∩ ⋃ j ∈ s, product_upper_set (p j) = ⋃ j ∈ s, product_upper_set (p j ⊔ p k) := by
      simp only [inter_iUnion₂, valuation_ball_sup_eq_inter, inter_comm]
    rw [inf_comm, sup_inf_distrib] at h₁
    rw [e, ← h₃, real_part_eq_val, ← ih p] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    linarith

def CoefficientData (x y : step_function_structure_entropy_decomposition_determinant L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset step_approximation_property_sieve_bilinear_intersection_axioms, U = s.sup (corner_pair x y) ∧ A = ⋃ p ∈ s, product_upper_set p

namespace CoefficientData
variable {x y : step_function_structure_entropy_decomposition_determinant L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem bot_2 : CoefficientData x y ⊥ ∅ := ⟨∅, by simp, by simp⟩
theorem basic_pair_single_basic (p : step_approximation_property_sieve_bilinear_intersection_axioms) : CoefficientData x y (corner_pair x y p) (product_upper_set p) := ⟨{p}, by simp, by simp⟩
theorem top : CoefficientData x y ⊤ univ := ⟨{(⊥, ⊥)}, by simp [corner_pair], by simp [product_upper_set]⟩
theorem height_sup_le_bounded_arithmetic_instances_3 (h : CoefficientData x y U A) (h' : CoefficientData x y V B) : CoefficientData x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem good_map_inter (h : CoefficientData x y U A) (h' : CoefficientData x y V B) : CoefficientData x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun r => r.1 ⊔ r.2, ?_, ?_⟩
  · rw [sup_inf_product_decomposition, Finset.sup_image]; rfl
  · rw [union_inter_union_eq_biUnion_prod, Finset.set_biUnion_finset_image]
theorem val_eq_real (h : CoefficientData x y U A) : val U = (joint_step_measure x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  simpa using val_sup_eq_real_iUnion x y s id
theorem measurable_set_of_relation (h : CoefficientData x y U A) : MeasurableSet A := by
  obtain ⟨s, -, rfl⟩ := h
  exact Finset.measurableSet_biUnion s fun p _ => measurableSet_valuation_ball p
theorem lift_zero_mem (h : CoefficientData x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  exact Finset.sup_induction (p := (· ∈ 𝒜)) bot (fun _ ha _ hb => 𝒜.sup_mem ha hb)
    fun ⟨a, b⟩ _ => 𝒜.inf_mem (by induction a <;> simp [top, hx]) (by induction b <;> simp [top, hy])
end CoefficientData

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
