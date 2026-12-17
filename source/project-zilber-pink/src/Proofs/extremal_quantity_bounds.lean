module

public import Proofs.augmented_label_family

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
open Flat (eval_subst_valuation)

def label_set (L : Type) [DecidableEq L] : Finset (augmented_label L) := {.o, .z}

theorem o_is_in_set {L : Type} [DecidableEq L] : augmented_label.o ∈ label_set L := by
  simp [label_set]

theorem weighted_labeling_data.h_le_sup_norm_eval (H : weighted_labeling_data) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) :
    h ≤ eval_subst_valuation fun v : label_set H.L => H.valuation_subring_from_prime_ideal_valuation_galois_descent h s v :=
  (dist_zero_point_eq_t hh).symm.le.trans
    (dist_bounded_by_diameter (fun v : label_set H.L => H.valuation_subring_from_prime_ideal_valuation_galois_descent h s v) ⟨.o, o_is_in_set⟩ ⟨.z, by simp [label_set]⟩)

theorem weighted_labeling_data.sup_norm_eval_upper_bound (H : weighted_labeling_data) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) :
    eval_subst_valuation (H.valuation_subring_from_prime_ideal_valuation_galois_descent h s) ≤ s + Real.pi * R :=
  length_bound_via_segments _ (hh.trans hs) hR fun v => by
    cases v with
    | o => exact .inl (by simpa [weighted_labeling_data.valuation_subring_from_prime_ideal_valuation_galois_descent] using hR)
    | z => exact .inr ⟨h, ⟨hh, hs⟩, rfl⟩
    | t => exact .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩
    | fiber_product_construction l => exact .inl (hd l)

namespace theta_function_properties_trace_identities_and_valuation_bounds
variable {H : weighted_labeling_data} {K : Type} [Fintype K] {A B C : theta_function_properties_trace_identities_and_valuation_bounds H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : theta_function_properties_trace_identities_and_valuation_bounds H K) (F : Flat) (h s G : ℝ) : ℝ := (A.flat_instance_construction h s).ex F G

theorem approximation_data_structure_inner_product_convergence.ex_plus_one_le_2n_plus_51 (hr : A.approximation_data_structure_inner_product_convergence B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G :=
  flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (hr.g_S_bound h s) hG

open Classical in
@[reducible] def predicate_monotone_in_radius_v2 (A : theta_function_properties_trace_identities_and_valuation_bounds H K) (p : A.O → A.Z → Prop) : theta_function_properties_trace_identities_and_valuation_bounds H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem ex_le_degree_filter (A : theta_function_properties_trace_identities_and_valuation_bounds H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ)
    (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.predicate_monotone_in_radius_v2 fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, augmented_label.height_bind_le A.O A.Z K H.X v → ℕ :=
    @augmented_label.rec _ (fun v => augmented_label.height_bind_le A.O A.Z K H.X v → ℕ) α β (fun _ => 0) fun _ _ => 0
  have hg (x : ∀ v, augmented_label.height_bind_le A.O A.Z K H.X v) : ∑ v, g v (x v) = α (x .o) + β (x .z) := by
    simp [g, augmented_label.sum_eq]
  have hd := restriction_to_degree_preserves_morphism (A.flat_instance_construction h s) g e fun x hx => hg x ▸ he _ _ _ _ hx
  have hT : (fun x => if ∑ v, g v (x v) = e then (A.flat_instance_construction h s).T x else 0) =
      ((A.predicate_monotone_in_radius_v2 fun a b => α a + β b = e).flat_instance_construction h s).T := by
    funext x
    simp only [hg]
    split_ifs <;> rfl
  rw [hT] at hd
  exact flat_instance_indexed_norm_entropy_fiber.filtered_ring_structure_witt_verschiebung_filtration.ex_plus_one_le_2n_plus_51 F hd hG

def scaled_ker_projection (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) (h s : ℝ) : ∀ v, ((A ⊞ B).flat_instance_construction h s).X v → Bool :=
  augmented_label.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem sum_eval_property (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) (h s : ℝ) : ((A ⊞ B).flat_instance_construction h s).consistent_coloring (label_set H.L) (scaled_ker_projection A B h s) := by
  intro x hx u hu v boolean_component_weight
  obtain ⟨a, b, k, y, rfl⟩ := augmented_label.state_surjective x
  simp only [label_set, mem_insert, mem_singleton] at hu boolean_component_weight
  rcases a with a | a <;> rcases b with b | b <;>
    first | exact absurd rfl hx | rcases hu with rfl | rfl <;> rcases boolean_component_weight with rfl | rfl <;> rfl

omit [Fintype K] in
theorem left_component_embeds_A (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) : A.approximation_data_structure_inner_product_convergence ((A ⊞ B).predicate_monotone_in_radius_v2 fun a _ => a.isLeft = true) :=
  approximation_data_structure_inner_product_convergence.dominates_of_map Sum.inl Sum.inl (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem right_component_embeds_B (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) : B.approximation_data_structure_inner_product_convergence ((A ⊞ B).predicate_monotone_in_radius_v2 fun a _ => a.isLeft = false) :=
  approximation_data_structure_inner_product_convergence.dominates_of_map Sum.inr Sum.inr (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem A_embeds_left_component (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) : ((A ⊞ B).predicate_monotone_in_radius_v2 fun a _ => a.isLeft = true).approximation_data_structure_inner_product_convergence A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a = a' then 1 else 0) 0,
    Sum.elim (fun b b' => if b = b' then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

omit [Fintype K] in
theorem B_embeds_right_component (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) : ((A ⊞ B).predicate_monotone_in_radius_v2 fun a _ => a.isLeft = false).approximation_data_structure_inner_product_convergence B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a = a' then 1 else 0,
    Sum.elim 0 fun b b' => if b = b' then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

theorem ex_subadditive_direct_sum (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) (hG : 0 < G) (hV : eval_subst_valuation (H.valuation_subring_from_prime_ideal_valuation_galois_descent h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  have hs := flat_instance_indexed_norm_entropy_fiber.ex_sum_to_prod F ((A ⊞ B).flat_instance_construction h s)
    (fun i => (((A ⊞ B).predicate_monotone_in_radius_v2 fun a _ => a.isLeft = i).flat_instance_construction h s).T) hG hV
  have hT : ∑ i, (((A ⊞ B).predicate_monotone_in_radius_v2 fun a _ => a.isLeft = i).flat_instance_construction h s).T = ((A ⊞ B).flat_instance_construction h s).T := by
    rw [Fintype.sum_bool]
    funext x
    cases hx : Sum.isLeft (x .o) <;> simp [hx]
  rw [hT, Fintype.sum_bool] at hs
  exact hs.trans
    (add_le_add (approximation_data_structure_inner_product_convergence.ex_plus_one_le_2n_plus_51 F (A_embeds_left_component A B) hG) (approximation_data_structure_inner_product_convergence.ex_plus_one_le_2n_plus_51 F (B_embeds_right_component A B) hG))

theorem ex_superadditive_direct_sum (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have hc := flat_instance_indexed_norm_entropy_fiber.fiber_decomposition_ex_bound F ((A ⊞ B).flat_instance_construction h s) (label_set H.L) (scaled_ker_projection A B h s) (sum_eval_property A B h s) o_is_in_set hG
    (hh.trans (H.h_le_sup_norm_eval (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at hc
  exact (add_le_add (approximation_data_structure_inner_product_convergence.ex_plus_one_le_2n_plus_51 F (left_component_embeds_A A B) hG)
    (approximation_data_structure_inner_product_convergence.ex_plus_one_le_2n_plus_51 F (right_component_embeds_B A B) hG)).trans hc

def Le (F : Flat) (h s G c : ℝ) (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) : Prop :=
  ∀ Z : theta_function_properties_trace_identities_and_valuation_bounds H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem approximation_data_structure_inner_product_convergence.le (hr : A.approximation_data_structure_inner_product_convergence B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact approximation_data_structure_inner_product_convergence.ex_plus_one_le_2n_plus_51 F (hr.approx_add_shift Z) hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) :
    Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.le_right_embedding (h₁ : Le F h s G c A B) (h₂ : B.approximation_data_structure_inner_product_convergence C) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c A C := fun Z =>
  (h₁ Z).trans (mul_le_mul_of_nonneg_left (approximation_data_structure_inner_product_convergence.ex_plus_one_le_2n_plus_51 F (h₂.approx_add_shift Z) hG) hc)

theorem approximation_data_structure_inner_product_convergence.le_left_embedding (h₁ : A.approximation_data_structure_inner_product_convergence B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C :=
  fun Z => (approximation_data_structure_inner_product_convergence.ex_plus_one_le_2n_plus_51 F (h₁.approx_add_shift Z) hG).trans (h₂ Z)

theorem Le.approx_add_shift (h₁ : Le F h s G c A B) (C : theta_function_properties_trace_identities_and_valuation_bounds H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  (approximation_data_structure_inner_product_convergence.ex_plus_one_le_2n_plus_51 F (dominates_add_assoc_forward A C Z) hG).trans
    ((h₁ (C ⊞ Z)).trans (mul_le_mul_of_nonneg_left (approximation_data_structure_inner_product_convergence.ex_plus_one_le_2n_plus_51 F (dominates_add_assoc_backward B C Z) hG) hc))

theorem Le.le_add_left_2 (h₁ : Le F h s G c A B) (C : theta_function_properties_trace_identities_and_valuation_bounds H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (dominates_add_comm C A).le_left_embedding ((h₁.approx_add_shift C hc hG).le_right_embedding (dominates_add_comm B C) hc hG) hG

end theta_function_properties_trace_identities_and_valuation_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
