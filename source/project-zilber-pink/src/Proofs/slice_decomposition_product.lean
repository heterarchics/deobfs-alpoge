import Mathlib
import Proofs.reindex_structure_transfer
import Proofs.polynomial_vanishing_closure
import Proofs.ring_hom_extension
import Proofs.transcendence_degree
import Proofs.homogenization_ideal_membership
import Proofs.vanishing_ideal_topology
import Proofs.filter_dimension_noetherian
import Proofs.coordinate_projection
import Proofs.complex_automorphism_extension
import Proofs.transcendence_degree_embedding
import Proofs.homogeneous_vanish_transfer

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.U.main_hypotheses_bundle_automorphic_transfer_framework_2
open almost_complex_lattice_automorphic MvPolynomial Function

section
variable {D E : almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def slice_component_ackermann_dominated_approximation (i : Fin j) (z : vec_2 E.n ℝ) : vec_2 D.n ℝ := fun a => z (e (i, a))

theorem recombine_slices_gives_original (z : vec_2 E.n ℝ) : fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e (fun i => slice_component_ackermann_dominated_approximation e i z) = z := by
  funext k
  simp [fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing, slice_component_ackermann_dominated_approximation]

theorem slice_of_recombine (p : Fin j → vec_2 D.n ℝ) (i : Fin j) : slice_component_ackermann_dominated_approximation e i (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p) = p i := by
  funext a
  simp [fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing, slice_component_ackermann_dominated_approximation]

theorem generator_in_K (nat_poly_bound_growth_bound_predicates : fast_growing_bounds_algebraic.U.product_dimension_structure e) (z : vec_2 E.n ℝ) : z ∈ E.X ↔ ∀ i, slice_component_ackermann_dominated_approximation e i z ∈ D.X := by
  conv_lhs => rw [← recombine_slices_gives_original e z]
  exact nat_poly_bound_growth_bound_predicates.2.1 _

theorem product_swap_identity {κ : Type} (f : Fin j → κ → ℂ) (c d : Fin j → κ) (i : Fin j) :
    (∏ l, f l (c l)) * ∏ l, f l (d l) = (∏ l, f l (update c i (d i) l)) * ∏ l, f l (update d i (c i) l) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : l = i
  · subst h
    simp [mul_comm]
  · simp [update_of_ne h]

theorem theta_generates_filter (nat_poly_bound_growth_bound_predicates : fast_growing_bounds_algebraic.U.product_dimension_structure e) {κ : Type} [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (m : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting D.X θ 𝒯) : ∃ hl_bound : Finset (Finset (Fin j → κ)), matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting E.X (fast_growing_bounds_algebraic.U.reindexed_product_function e θ) hl_bound := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin j => 𝒯).image Fintype.piFinset, ?_, ?_, ?_⟩
  · intro z hz h0
    have h := (generator_in_K e nat_poly_bound_growth_bound_predicates z).1 hz
    have hc : ∀ i, ∃ t, θ (slice_component_ackermann_dominated_approximation e i z) t ≠ 0 := fun i => Function.ne_iff.1 (m.ne _ (h i))
    choose c hc using hc
    have h1 : (∏ i, θ (slice_component_ackermann_dominated_approximation e i z) (c i)) = 0 := congrFun h0 c
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hc i) h1
  · intro z hz
    have h := (generator_in_K e nat_poly_bound_growth_bound_predicates z).1 hz
    choose T hT hT' using fun i => m.Z_F_family _ (h i)
    refine ⟨Fintype.piFinset T, Finset.mem_image.2 ⟨T, Fintype.mem_piFinset.2 hT, rfl⟩, ?_⟩
    refine Finset.prod_ne_zero_iff.2 fun c hc => ?_
    show (∏ i, θ (slice_component_ackermann_dominated_approximation e i z) (c i)) ≠ 0
    exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.1 (hT' i) _ (Fintype.mem_piFinset.1 hc i)
  · rintro x hx0 ⟨T', base_eval_product, h_aux_surj⟩ hrel
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 base_eval_product
    have hT := Fintype.mem_piFinset.1 hT
    obtain ⟨c0, hc0, h_eval_product⟩ : ∃ c0 : Fin j → κ, x c0 ≠ 0 ∧
        ∀ i, ∃ S ∈ 𝒯, ∏ t ∈ S, x (update c0 i t) ≠ 0 := by
      by_cases hE : ∃ l, T l = ∅
      · obtain ⟨l, hl⟩ := hE
        obtain ⟨c0, hc0⟩ := Function.ne_iff.1 hx0
        have hemp : (∅ : Finset κ) ∈ 𝒯 := by
          rw [← hl]
          exact hT l
        exact ⟨c0, hc0, fun _ => ⟨∅, hemp, by simp⟩⟩
      · push_neg at hE
        have kernel_nonzero : ∀ l, (T l).Nonempty := fun l => by simpa [Finset.nonempty_iff_ne_empty] using hE l
        have hmem : ∀ c ∈ Fintype.piFinset T, x c ≠ 0 := fun c hc => Finset.prod_ne_zero_iff.1 h_aux_surj c hc
        refine ⟨fun l => (kernel_nonzero l).choose, hmem _ (Fintype.mem_piFinset.2 fun l => (kernel_nonzero l).choose_spec),
          fun i => ⟨T i, hT i, Finset.prod_ne_zero_iff.2 fun t ht => hmem _ (Fintype.mem_piFinset.2 fun l => ?_)⟩⟩
        by_cases h : l = i
        · subst h
          simpa using ht
        · rw [update_of_ne h]
          exact (kernel_nonzero l).choose_spec
    have slice_by_index : ∀ c d : Fin j → κ, ∀ i, x c * x d = x (update c i (d i)) * x (update d i (c i)) := by
      intro c d i
      have h := hrel (1 + 1) (X c * X d - X (update c i (d i)) * X (update d i (c i)))
        (((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ d)).sub
          ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))) (fun τ _ => by
          simp only [eval_sub, eval_mul, eval_X]
          exact sub_eq_zero.2 (product_swap_identity (fun l => θ (slice_component_ackermann_dominated_approximation e l τ)) c d i))
      simp only [eval_sub, eval_mul, eval_X] at h
      exact sub_eq_zero.1 h
    have dec : ∀ c : Fin j → κ, ∀ s : Finset (Fin j), x c * x c0 ^ s.card =
        x (fun l => if l ∈ s then c0 l else c l) * ∏ i ∈ s, x (update c0 i (c i)) := by
      intro c s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.card_insert_of_notMem hi, pow_succ, ← mul_assoc, ih, Finset.prod_insert hi]
        have h := slice_by_index (fun l => if l ∈ s then c0 l else c l) c0 i
        have h1 : update (fun l => if l ∈ s then c0 l else c l) i (c0 i) =
            fun l => if l ∈ insert i s then c0 l else c l := by
          funext l
          by_cases hl : l = i
          · subst hl
            simp
          · simp [update_of_ne hl, Finset.mem_insert, hl]
        rw [h1] at h
        simp only [hi, ↓reduceIte] at h
        linear_combination (∏ i ∈ s, x (update c0 i (c i))) * h
    have h_homogeneous_vanish : ∀ i (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ D.X, eval (θ τ) P = 0) →
        eval (fun t => x (update c0 i t)) P = 0 := by
      intro i k P hP hV
      have h := hrel k (rename (fun t => update c0 i t) P) hP.rename_isHomogeneous (fun τ hτ => by
        have hs := (generator_in_K e nat_poly_bound_growth_bound_predicates τ).1 hτ
        rw [eval_rename]
        have h3 : (fast_growing_bounds_algebraic.U.reindexed_product_function e θ τ ∘ fun t => update c0 i t) =
            fun t => (∏ l ∈ Finset.univ.erase i, θ (slice_component_ackermann_dominated_approximation e l τ) (c0 l)) * θ (slice_component_ackermann_dominated_approximation e i τ) t := by
          funext t
          show (∏ l, θ (slice_component_ackermann_dominated_approximation e l τ) (update c0 i t l)) = _
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self,
            Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
        rw [h3, approximation_growth_bounds.U.adjoin_closure_property.scaling hP, hV _ (hs i), mul_zero])
      rw [eval_rename] at h
      exact h
    have h_update_ne_zero : ∀ i, (fun t => x (update c0 i t)) ≠ 0 := fun i h => hc0 (by
      have := congrFun h (c0 i)
      simpa using this)
    choose τ hτ embed_extended_into_augmented using fun i => m.image _ (h_update_ne_zero i) (h_eval_product i) (h_homogeneous_vanish i)
    choose s hs0 hs using fun i => show ∃ s : ℂ, s ≠ 0 ∧ (fun t => x (update c0 i t)) = s • θ (τ i) from embed_extended_into_augmented i
    refine ⟨fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e τ, (nat_poly_bound_growth_bound_predicates.2.1 τ).2 hτ, ?_⟩
    show ∃ s : ℂ, s ≠ 0 ∧ x = s • fast_growing_bounds_algebraic.U.reindexed_product_function e θ (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e τ)
    refine ⟨x c0 * (x c0 ^ j)⁻¹ * ∏ i, s i,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hc0))) (Finset.prod_ne_zero_iff.2 fun i _ => hs0 i), ?_⟩
    funext c
    have hd := dec c Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at hd
    have hu : ∏ i, x (update c0 i (c i)) = (∏ i, s i) * ∏ i, θ (τ i) (c i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := congrFun (hs i) (c i)
      simpa using this
    rw [Pi.smul_apply, smul_eq_mul]
    show x c = _ * ∏ i, θ (slice_component_ackermann_dominated_approximation e i (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e τ)) (c i)
    simp only [slice_of_recombine]
    rw [← mul_inv_cancel_right₀ (pow_ne_zero j hc0) (x c), hd, hu]
    ring

end

theorem trivial_height_bounds_and_homogenization : fast_growing_bounds_algebraic.U.adjoin_closure_property := by
  intro D E j e C nat_poly_bound_growth_bound_predicates W K hK h_pow_le_23 hW
  have hM := (C.base 3 (by norm_num) (by norm_num)).1.model
  obtain ⟨hl_bound, hM'⟩ := theta_generates_filter e nat_poly_bound_growth_bound_predicates (C.θ 3) (C.𝒯 3) hM
  have matrix_right_inverse := matrix_quadratic_form_bounds.F.main_result_transcendence matrix_quadratic_form_bounds.F.field_instance_declaration
  have proj_second_component := matrix_quadratic_form_bounds.F.main_theorem_implication matrix_right_inverse matrix_quadratic_form_bounds.F.z_component_vanishes
  have p2 := matrix_quadratic_form_bounds.F.main_theorem_implication_chain_2 matrix_right_inverse matrix_quadratic_form_bounds.F.z_component_vanishes proj_second_component matrix_quadratic_form_bounds.F.polynomial_q_identity (matrix_quadratic_form_bounds.F.implies_from matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main)
  have n1 := (matrix_quadratic_form_bounds.F.filter_dim_main_theorem _ _ _ (proj_second_component _ _ _ _ _ hM).1).2.2.2.2
  have shift_two := (matrix_quadratic_form_bounds.F.filter_dim_main_theorem _ _ _ (proj_second_component _ _ _ _ _ hM').1).2.2.2
  have H : approximation_growth_bounds.U.adjoin_closure_property.good_element_structure_graded_factorization_step D.X (C.θ 3) E.X (fast_growing_bounds_algebraic.U.reindexed_product_function e (C.θ 3)) (matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3)))
      (matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ 3))) (matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 E.X (matrix_quadratic_form_bounds.F.theta_specialization (fast_growing_bounds_algebraic.U.reindexed_product_function e (C.θ 3))))
      (matrix_quadratic_form_bounds.F.dim E.X (matrix_quadratic_form_bounds.F.theta_specialization (fast_growing_bounds_algebraic.U.reindexed_product_function e (C.θ 3)))) (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e) id := by
    refine ⟨fun W K a b => ((p2 _ _ _ _ _ hM).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, hM.ne, (matrix_quadratic_form_bounds.F.z_component_vanishes _ _ _ _ _ hM').1,
      fun W W' a => (shift_two.2 W a).2 W', fun τ h => ⟨(nat_poly_bound_growth_bound_predicates.2.1 τ).2 h, fun c => ?_⟩, Function.surjective_id⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · show (∏ i, C.θ 3 (slice_component_ackermann_dominated_approximation e i (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e τ)) (c i)) = _
      simp only [slice_of_recombine, id]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.subpolynomial_counting_bound hW K
  exact ⟨p, h1, h2, h4.trans (shift_two.1 _ _ h3)⟩

end fast_growing_bounds_algebraic.U.main_hypotheses_bundle_automorphic_transfer_framework_2
