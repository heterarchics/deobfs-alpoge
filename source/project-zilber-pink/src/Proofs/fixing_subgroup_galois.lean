import Proofs.twisted_lie_algebra_projection
import Proofs.matrix_entry_bounds_3
import Proofs.galois_orbit_membership_2
import Proofs.admissible_ring_torsion
import Proofs.bounded_integrality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open Matrix Module NumberField almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.E matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open frobenius_lift_framework (rule_entry OpSubgroupStructure matrix_reduction_relation)
open scoped IntermediateField

abbrev bounded_chart_structure (k : vector_field_and_frame_conditions) : Subgroup (ℂ ≃+* ℂ) := fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ)
theorem fixing_subgroup_membership {k : vector_field_and_frame_conditions} {σ : ℂ ≃+* ℂ} : σ ∈ bounded_chart_structure k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
open Polynomial in
theorem e7_base_result (f1 : bilinear_form_shift_operator.solve_linear_system) {k k₂ : vector_field_and_frame_conditions} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k₂] {H : Subgroup (bounded_chart_structure k)} (i : H.index ≠ 0)
    (h : ∀ g : bounded_chart_structure k, g.1 ∈ bounded_chart_structure k₂ → g ∈ H) : ∃ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      finrank ℚ k' ≤ finrank ℚ k * H.index ∧ ∀ g : bounded_chart_structure k, g.1 ∈ bounded_chart_structure k' → g ∈ H := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k₂
  have h1 : ∀ g : bounded_chart_structure k, g.1 θ = θ → g ∈ H := fun g e => h g (fixing_subgroup_membership.2 fun a u => DFunLike.congr_fun
    ((Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).1 hθ
      (a₁ := g.1.toRingHom.toRatAlgHom.comp k₂.val) (a₂ := k₂.val) e) ⟨a, u⟩)
  obtain ⟨O, hO⟩ : ∃ O : Finset ℂ, ∀ z, z ∈ O ↔ ∃ g ∈ H, g.1 θ = z := Set.Finite.exists_finset
    ((Set.finite_range fun φ : k₂ →ₐ[ℚ] ℂ => φ θ).subset fun _ ⟨g, _, e⟩ => ⟨g.1.toRingHom.toRatAlgHom.comp k₂.val, e⟩)
  have h2 : ∀ σ : ℂ ≃+* ℂ, (∏ z ∈ O, (X - C z)).map σ.toRingHom = ∏ z ∈ O, (X - C (σ z)) := fun σ => by simp [Polynomial.map_prod]
  have h3 : ∀ g ∈ H, ∀ j, g.1 ((∏ z ∈ O, (X - C z)).coeff j) = (∏ z ∈ O, (X - C z)).coeff j := fun g u j =>
    (coeff_map g.1.toRingHom j).symm.trans (congrArg (coeff · j) ((h2 g.1).trans (Finset.prod_nbij' g.1 g⁻¹.1
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g * g', H.mul_mem u w.1, congrArg g.1 w.2⟩)
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g⁻¹ * g', H.mul_mem (H.inv_mem u) w.1, congrArg g⁻¹.1 w.2⟩)
      (fun z _ => g.1.symm_apply_apply z) (fun z _ => g.1.apply_symm_apply z) fun _ _ => rfl)))
  haveI := H.fintypeOfIndexNeZero i
  obtain ⟨k', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := f1 k (∏ z ∈ O, (X - C z)).support (fun j => (∏ z ∈ O, (X - C z)).coeff j)
    (Finset.univ.image fun (q : bounded_chart_structure k ⧸ H) j => q.out.1 ((∏ z ∈ O, (X - C z)).coeff j)) fun σ u => by
      obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, fixing_subgroup_membership.2 u⟩
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun j => by rw [e]; exact congrArg σ (h3 g.1 g.2 j)⟩
  refine ⟨k', a1, a2, a3.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm)), fun g u => ?_⟩
  have h4 : (∏ z ∈ O, (X - C z)).map g.1.toRingHom = ∏ z ∈ O, (X - C z) := Polynomial.ext fun j => (coeff_map _ j).trans
    (fixing_subgroup_membership.1 u _ ((em _).elim (fun v => a_le_t_minus_invR_times_J_with_Q ⟨j, v⟩) fun v => notMem_support_iff.1 v ▸ zero_mem k'))
  have h5 := congrArg (eval (g.1 θ)) ((h2 g.1).symm.trans h4)
  rw [eval_prod, eval_prod, Finset.prod_eq_zero ((hO θ).2 ⟨1, H.one_mem, rfl⟩) (by simp), eq_comm, Finset.prod_eq_zero_iff] at h5
  obtain ⟨_, v, e⟩ := h5
  obtain ⟨g', w, rfl⟩ := (hO _).1 v
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at e
  exact (H.mul_mem_cancel_left (H.inv_mem w)).1 (h1 _ ((congrArg g'⁻¹.1 e).trans (g'.1.symm_apply_apply _)))

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {y : vec_2 D.n ℝ} {k : vector_field_and_frame_conditions}
theorem of_card_le_r (c2 : F.main_rank_bound) (h : y ∈ D.X) {β : gl_int D.n} (b : β ∈ D.tag_of 3) (e : multiplicative_action_instance β y = y) : β = 1 := by
  have w : D.shifted_set ⊥ y = {y} := Set.eq_singleton_iff_unique_mem.2 ⟨bounded_lattice_approximation.y_in h, fun x u => sub_eq_zero.1
    ((real_span_le_iff (W := ⊥)).2 (fun a v => (Submodule.mem_bot ℚ).1 v ▸ funext fun _ => Rat.cast_zero) u.2)⟩
  have := (c2 D ⊥ y β b ⟨bounded_lattice_approximation.trivial_submodule_point_properties h, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (ext_iff_mulVec.2 fun a => embedding_injective_transfer_structure_congruence ((embedding_mul_vec _ a).trans ((this _ (mem_iff_ad_zero.2 fun x u => by
    rw [(Submodule.mem_bot ℚ).1 u, ad_zero_simultaneous_diagonalization_lie, zero_mulVec])).trans (congrArg cast_vec_int_to_rat (one_mulVec a).symm))))
theorem co_exp_ad_eq_xi (m0 : galois_analytic_division_framework) {σ y' u u'} (a : C.is_Galois_equivariant_pair σ y y u) (b : C.is_Galois_equivariant_pair σ y y' u') :
    ∃ β ∈ D.tag_of 3, y' = multiplicative_action_instance β y ∧ ∀ N, 0 < N → congruent_mod_n N (u' N) (β.1 * u N) := by
  simpa using (m0 D (transfer_from_class C) σ y y u a).2.1 1 (one_mem _) y' u' ((bounded_lattice_approximation.gl_rep_one y).symm ▸ b)
theorem is_lift_unique (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) {σ u u'} (a : C.is_Galois_equivariant_pair σ y y u) (b : C.is_Galois_equivariant_pair σ y y u') (N : ℕ) (p : 0 < N) : congruent_mod_n N (u' N) (u N) := by
  obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := co_exp_ad_eq_xi m0 a b
  simpa [of_card_le_r c2 (C.wf _ _ _ _ a).1 bound_iterated k_leq_R_bound.symm] using card_le_two_pow_T N p
theorem set_antitone_in_M {M M' : ℕ} (d : M ∣ M') : D.tag_of M' ≤ D.tag_of M := Subgroup.closure_mono fun _ h => ⟨h.1, approx_cong_of_dvd d h.2⟩
theorem cocycle_ray_open (lv : F.theta_abelian_variety_heights) (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) (opaque_implication_3 : diophantine_approximation_and_covering) (h : C.monotone_predicate_le k y) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : ∃ k₂ : vector_field_and_frame_conditions,
    FiniteDimensional ℚ k₂ ∧ ∀ σ ∈ bounded_chart_structure k₂, ∀ u, C.is_Galois_equivariant_pair σ y y u → congruent_mod_n M (u M) 1 := by
  obtain ⟨B, z⟩ := C.base M p d
  haveI := h.2.1
  haveI := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have a1 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ u, C.is_Galois_equivariant_pair σ y y u → ∃ β ∈ D.tag_of 3, multiplicative_action_instance β y ∈ D.X ∧ congruent_mod_n M (β.1 * u M) 1 ∧
      matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (fun i => σ (C.θ M y i)) (C.θ M (multiplicative_action_instance β y)) := fun σ e u m => by
    obtain ⟨y', u', m', c⟩ := (C.ex M σ p d e).1 y h.1
    obtain ⟨β, bound_iterated, rfl, card_le_two_pow_T⟩ := co_exp_ad_eq_xi m0 m m'
    exact ⟨β, bound_iterated, (C.wf _ _ _ _ m').2.1, relation_M_transitive (relation_M_symmetric (card_le_two_pow_T M p)) c, ((C.ex M σ p d e).2 _ _ _ m' c).2.2⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y h.1)
  have a2 : ∀ i, IsIntegral ℚ (C.θ M y i / C.θ M y j) := fun i => by
    haveI : Countable (gl_int D.n) := (Units.val_injective (α := sq_matrix D.n ℤ)).countable (β := Fin D.n → Fin D.n → ℤ)
    refine isIntegral_trans (A := ↥(k ⊔ ℚ⟮C.ζ M⟯)) _ (IsAlgebraic.isIntegral ((matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main (k ⊔ ℚ⟮C.ζ M⟯).toSubfield
      N.bounded_integrality.finsupp_of_tuple).2.1 _ ((Set.countable_range fun β => C.θ M (multiplicative_action_instance β y) i / C.θ M (multiplicative_action_instance β y) j).mono ?_)))
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (opaque_implication_3 D C k y h).2.1 σ fun a v => s a (le_sup_left (α := vector_field_and_frame_conditions) v)
    obtain ⟨β, -, -, -, b⟩ := a1 σ (s _ (le_sup_right (α := vector_field_and_frame_conditions) (IntermediateField.mem_adjoin_simple_self ℚ _))) u m
    exact ⟨β, (p_adic_density_averaging.normalize_proportional b i j).trans (map_div₀ σ _ _).symm⟩
  refine ⟨.adjoin ℚ (insert (C.ζ M) (Set.range fun i => C.θ M y i / C.θ M y j)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_insert.2 ⟨z.isIntegral, Set.forall_mem_range.2 a2⟩), fun σ s u m => ?_⟩
  replace s := fun a v => fixing_subgroup_membership.1 s a (IntermediateField.subset_adjoin ℚ _ v)
  obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T, t, t0, block_matrix_assembly⟩ := a1 σ (s _ (.inl rfl)) u m
  obtain ⟨γ, c1, s2_computable⟩ := (B.sep y h.1 _ k_leq_R_bound).1 ⟨t * σ (C.θ M y j) / C.θ M y j, div_ne_zero (mul_ne_zero t0 (σ.map_ne_zero_iff.2 hj)) hj,
    block_matrix_assembly.trans (funext fun i => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_comm, ← s (C.θ M y i / C.θ M y j) (.inr ⟨i, rfl⟩),
        mul_left_comm, ← map_mul, div_mul_cancel₀ _ hj])⟩
  obtain rfl : γ = β := inv_mul_eq_one.1 (of_card_le_r c2 h.1 (mul_mem (inv_mem (set_antitone_in_M d c1)) bound_iterated) (by
    rw [bounded_lattice_approximation.action_composition_group_action_height_bounds_2, s2_computable, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]))
  exact relation_M_transitive (one_mul (u M) ▸ relation_M_symmetric (approx_cong_mul (((lv D M).1 γ).1 c1).2 congruent_mod_N_refl) :) card_le_two_pow_T
theorem rep (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) (opaque_implication_3 : diophantine_approximation_and_covering) (poly_size_bound : central_element_commutation_transfer_structure_congruence) (h : C.monotone_predicate_le k y) :
    ∃ ρ : bounded_chart_structure k → ℕ → sq_matrix D.n ℤ, (∀ g, C.is_Galois_equivariant_pair g.1 y y (ρ g)) ∧ structure_lt_m D ρ := by
  choose ρ m using fun g : bounded_chart_structure k => (opaque_implication_3 D C k y h).2.1 g.1 (fixing_subgroup_membership.1 g.2)
  exact ⟨ρ, m, fun g => have w := C.wf _ _ _ _ (m g); ⟨w.2.2.1, fun N p => ⟨is_lift_unique c2 m0 (u := fun _ => 1) ((C.one y h.1 _ _).2
    ⟨1, one_mem _, (bounded_lattice_approximation.gl_rep_one y).symm, fun _ _ => congruent_mod_N_refl⟩) (m 1) N p, fun N' d => w.2.2.2.1 N' N p d,
    fun g' => is_lift_unique c2 m0 (C.mul _ _ _ _ _ _ _ (m g') (m g)) (m (g * g')) N p, fun a => (w.2.2.2.2 N p a).1,
    fun z c => poly_size_bound D C _ _ _ _ (m g) z (fun x => ext_iff_mulVec.2 fun b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (c x trivial).2 b trivial]) N p⟩⟩⟩
theorem condition_k_monotone_in_k {k' : vector_field_and_frame_conditions} (h : C.monotone_predicate_le k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.monotone_predicate_le k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem abs_le_mul_height_one {k' : vector_field_and_frame_conditions} {η η' : ℝ} (h : C.bounded_growth_embeddings k y η) (l : k ≤ k') (e : η ≤ η') : C.bounded_growth_embeddings k' y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨l (h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem triangle_inequality_gsm {p E E' M M' : ℕ} {v : rule_entry p} {x : vec_2 D.n ℝ} (h : matrix_reduction_relation C v E M' x y) (l : E ≤ E') (d : M ∣ M') :
    matrix_reduction_relation C v E' M x y := fun κ m f a b => by
  obtain ⟨α, j, a1, a2, a3, ⟨i, A, a_le_t_minus_invR_times_J_with_Q⟩, ackermann_bound_by_A⟩ := h κ m f ⟨a.1, a.2.1, fun γ u => a.2.2 γ (set_antitone_in_M d u)⟩ b
  obtain ⟨c, rfl⟩ := d
  have : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le a2)
  refine ⟨α, j, a1, a2.trans l, a3, ⟨i, (c : ℤ) • A, a_le_t_minus_invR_times_J_with_Q.trans (Matrix.ext fun _ _ => by
    simp only [frobenius_lift_framework.map_int_to_rat, Matrix.smul_apply, map_apply, smul_eq_mul]; push_cast; ring)⟩, ackermann_bound_by_A.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 v.hp.1.pos) (by gcongr))
      (pow_nonneg (Real.iSup_nonneg fun _ => v.ν.nonneg _) κ))⟩
variable (S : zeta_measure_structure)
theorem theorem_combining_ld_tb (f1 : bilinear_form_shift_operator.solve_linear_system) (lv : F.theta_abelian_variety_heights) (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) (opaque_implication_3 : diophantine_approximation_and_covering) (poly_size_bound : central_element_commutation_transfer_structure_congruence) {M Y : ℕ} {𝒢 : isomorphism_data_affine_map_intertwining D M} {η : ℝ}
    (h : (S.C D).monotone_predicate_le k y) (h' : (S.C D).bounded_growth_embeddings k y η) (p : 0 < M) (d : 3 ∣ M) (g : ∀ ρ : bounded_chart_structure k → _, (∀ g, (S.C D).is_Galois_equivariant_pair g.1 y y (ρ g)) →
      structure_lt_m D ρ → ∃ G₁ : Subgroup (bounded_chart_structure k), G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢) :
    ∃ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ finrank ℚ k * Y ∧ ∀ (k'' : vector_field_and_frame_conditions) (X : ℝ), FiniteDimensional ℚ k'' → k' ≤ k'' →
      η ≤ X → finrank ℚ k'' ≤ X → complex_structure_data S M 𝒢 k'' X y := by
  obtain ⟨ρ, m, r⟩ := rep c2 m0 opaque_implication_3 poly_size_bound h
  obtain ⟨G₁, g1, g2, eta2_over_eta3_cubed⟩ := g ρ m r
  have two_pow_le_ack_three := pow_pos p 3
  obtain ⟨k₂, _, o⟩ := cocycle_ray_open lv c2 m0 opaque_implication_3 h two_pow_le_ack_three (d.trans (dvd_pow_self M three_ne_zero))
  let φ : bounded_chart_structure k →* sq_matrix D.n (ZMod (M ^ 3)) := ⟨⟨fun g => (ρ g (M ^ 3)).map (Int.castRingHom _), (congruent_mod_N_iff_map_zmod.1 ((r 1).2 _ two_pow_le_ack_three).1).trans
    (Matrix.map_one _ (map_zero _) (map_one _))⟩, fun g g' => (congruent_mod_N_iff_map_zmod.1 (((r g).2 _ two_pow_le_ack_three).2.2.1 g')).trans Matrix.map_mul⟩
  have i := Subgroup.index_dvd_of_le (le_sup_left : G₁ ≤ G₁ ⊔ φ.ker)
  haveI := h.2.1
  obtain ⟨k', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := e7_base_result f1 (k₂ := k₂) (ne_zero_of_dvd_ne_zero g1 i) fun g u => Subgroup.mem_sup_right
    ((congruent_mod_N_iff_map_zmod.1 (o _ u _ (m g))).trans (Matrix.map_one _ (map_zero _) (map_one _)))
  refine ⟨k', a1, a3.trans (Nat.mul_le_mul_left _ ((Nat.le_of_dvd g1.bot_lt i).trans g2)), fun k'' X f l e e' =>
    ⟨condition_k_monotone_in_k h (a2.trans l) f, abs_le_mul_height_one h' (a2.trans l) e, e', fun u ⟨σ, s, w⟩ => ?_⟩⟩
  obtain ⟨a, u1, b, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := Subgroup.mem_sup_of_normal_right.1 (a_le_t_minus_invR_times_J_with_Q ⟨σ, fixing_subgroup_membership.2 fun a v => s a (l (a2 v))⟩
    (fixing_subgroup_membership.2 fun a v => s a (l v)))
  have := congrArg φ triple_product_of_t_minus_one_is_zero
  rw [map_mul, double_submodule_via_product, mul_one] at this
  exact Set.mem_of_eq_of_mem ((congruent_mod_N_iff_map_zmod.1 (is_lift_unique c2 m0 (m ⟨σ, _⟩) w _ two_pow_le_ack_three)).trans this.symm) (eta2_over_eta3_cubed a u1)
variable {S} {U 𝔱 : nat_le_mul_class D.n} {t x δ} {E E' : ℕ}
theorem _root_.almost_complex_lattice_automorphic.lie_adjugation_intertwining.toroidal_decomposition_data.le (h : toroidal_decomposition_data D y U t E x 𝔱 δ) (l : E ≤ E') : toroidal_decomposition_data D y U t E' x 𝔱 δ :=
  ⟨h.tor, ⟨h.reg.1, h.reg.2.1.imp fun _ u => ⟨u.1.trans l, u.2⟩, h.reg.2.2⟩, h.sub⟩
theorem fixed_point_implies_relation_simple_lie_algebra_realization (c : D.exists_commute 𝔱 = 𝔱) {z} (u : z ∈ real_span_lie 𝔱) : ∀ a ∈ 𝔱, spectral_sl2_analytic D z a := fun a v =>
  mem_span_iff_ad_zero.1 (c.symm ▸ coe_mem_real_span v : int_to_rat_coe a ∈ real_span_lie (D.exists_commute 𝔱)) z u
theorem _root_.almost_complex_lattice_automorphic.lie_adjugation_intertwining.toroidal_decomposition_data.lift_map_ring_equiv_compat (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (h : toroidal_decomposition_data D y U t E x 𝔱 δ) : ∀ z ∈ D.X, W.integrality_conditions_main δ z = z ↔ z = x := by
  have a : ∀ z, W.integrality_conditions_main δ z = z ↔ z ∈ real_span_lie 𝔱 := fun z => ⟨fun e => toR_mem_span_toR.2 fun φ => (h.tor.2.2 _).2 ((qlinear_map_matrix_vecMul_commute φ δ z).symm.trans
    (congrArg _ e)), fun u => (real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (coe_matrix_vecMul_commute δ b).trans (congrArg int_to_rat_coe ((h.tor.2.2 b).1 v))) u⟩
  have b : ∀ z ∈ real_span_lie 𝔱, transfer_structure_congruence.root_data_structure D 𝔱 0 z := fun z u => ⟨embedding_zero_transfer_structure_congruence ▸ zero_mem _, fun c v _ => fixed_point_implies_relation_simple_lie_algebra_realization h.tor.2.1 u c v⟩
  exact fun z u => (a z).trans ⟨fun v => bounded_approximation_properties.injectivity_on_fiber galois_gl_finite_fiber_3 (strong_implies_weak_condition h.tor.1) ⟨u, sub_mem v h.tor.1.2.2⟩ (b z v) (b x h.tor.1.2.2),
    fun e => e ▸ h.tor.1.2.2⟩
theorem coprime_cube_multiple_existence {q : ℕ} (h : q.Coprime 3) (B : ℕ) : ∃ M₀, 0 < M₀ ∧ 3 ∣ M₀ ∧ M₀.Coprime q ∧ ∀ M ≤ B, 0 < M → M.Coprime q → M ^ 3 ∣ M₀ :=
  ⟨3 * ∏ M ∈ (Finset.Icc 1 B).filter (·.Coprime q), M ^ 3, Nat.mul_pos three_pos (Finset.prod_pos fun _ u =>
    pow_pos (Finset.mem_Icc.1 (Finset.mem_filter.1 u).1).1 3), dvd_mul_right _ _, h.symm.mul_left (Nat.Coprime.prod_left fun _ u =>
      (Finset.mem_filter.1 u).2.pow_left 3), fun _ a b c => (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨b, a⟩, c⟩)).mul_left 3⟩

theorem property_under_hypotheses (f1 : bilinear_form_shift_operator.solve_linear_system) (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) (opaque_implication_3 : diophantine_approximation_and_covering) (t1 : ring_homomorphism_properties) (unit_l_adic_element : relation_preservation_under_U)
    (poly_size_bound : central_element_commutation_transfer_structure_congruence) (S : zeta_measure_structure) : complex_vanishing_from_base S := by
  intro iso padic_embedding_into_complex core engel_subalgebra_maximality D U₀ D' h_u0_property s1 cr s2
  obtain ⟨n, core⟩ := core D D' cr
  obtain ⟨c_i_in_E, engel_subalgebra_maximality⟩ := engel_subalgebra_maximality D cr n
  obtain ⟨nat_seq_to_real_seq, iso⟩ := iso D cr
  obtain ⟨c, core⟩ := core ((2 * nat_seq_to_real_seq + 4) * c_i_in_E)
  obtain ⟨countable_polynomial, padic_embedding_into_complex⟩ := padic_embedding_into_complex (n + 1) D U₀ D' h_u0_property s1 cr s2
  haveI : NumberField (⊥ : vector_field_and_frame_conditions) := ⟨⟩
  obtain ⟨c₁, bound_iterated⟩ : rho_structure fun W => (3 * (W + (NumberField.discr (⊥ : vector_field_and_frame_conditions)).natAbs)) ^ countable_polynomial := by pb
  obtain ⟨c₂, k_leq_R_bound⟩ : rho_structure fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ countable_polynomial := by pb
  obtain ⟨c₃, card_le_two_pow_T⟩ : rho_structure fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂ := by pb
  obtain ⟨c₄, block_matrix_assembly⟩ : rho_structure fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃ := by pb
  refine ⟨2 * c₄, fun y hy y' hy' k η U U' t B β e e' ψ i_two_ge_one h1 inv_gamma_mul_eq_one h2 gp ex bounded_of_succ iterated_power_tower_bounded_height_finiteness span_of_algebra_map_image => ?_⟩
  specialize padic_embedding_into_complex y hy y' hy' k η U U' t B β e e' ψ i_two_ge_one h1 inv_gamma_mul_eq_one h2 gp ex bounded_of_succ iterated_power_tower_bounded_height_finiteness span_of_algebra_map_image
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have c0_prime_bound : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at padic_embedding_into_complex ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at padic_embedding_into_complex x0 c0_prime_bound
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ countable_polynomial → a ≤ (3 * W') ^ countable_polynomial := fun d r W W' a w_of_EE_identity w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) countable_polynomial).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : nat_le_mul_class D.n} {σ u}, (∀ a ∈ V, spectral_sl2_analytic D z a) → (S.C D).is_Galois_equivariant_pair σ z z u → scalar_congruence_on_submodule V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ scaled_integrality ψ q N := fun W r w_of_EE_identity w_of_WEx_identity height_zero_real minimum_exponential_sum_implies_zero_derivative => by
    obtain ⟨W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max, extended_weight_root_height_bounds_3⟩ := x0 W w_of_EE_identity
    obtain ⟨p, v, E₁, P, p1, p2, two_pow_le_ack_three⟩ := padic_embedding_into_complex ⊥ r (by simp) height_zero_real
    replace p2 := (extract_witness_from_existential_bounded_field_degree_framework _ r W _ (p + E₁) w_of_EE_identity le_self_add le_add_self (w_of_WEx_identity.trans le_self_add) (by exact_mod_cast p2)).trans (bound_iterated W h_val_eq_max)
    obtain ⟨K, _, matrix_right_inverse, matrix_left_inverse⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.energy_minus_max_def.1, gp.energy_minus_max_def.2.imp fun _ u => ⟨u.1.trans W_Ex_zero_if_EE_eigen, u.2⟩⟩, gp.linear_form_in_ideal.1,
      fun i => (gp.linear_form_in_ideal.2.1 i).trans (Int.ofNat_le.2 W_Ex_zero_if_EE_eigen), gp.linear_form_in_ideal.2.2⟩ ex (bounded_of_succ.imp fun _ u => ⟨u.1.trans W_Ex_zero_if_EE_eigen, u.2⟩) iterated_power_tower_bounded_height_finiteness
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, q_bracket_bound, pm_identity, ev_negation_identity, -⟩ := two_pow_le_ack_three 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right minimum_exponential_sum_implies_zero_derivative).symm⟩
    have unit_shift_lemma := (matrix_left_inverse p E₁ x 𝔱 δ v.hp.1 q_bracket_bound pm_identity ev_negation_identity).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', pow_four_le_two_pow, ad_H_is_diagonalizable, hecke_Hv_satisfies_condition⟩ := padic_embedding_into_complex K (r * p) (matrix_right_inverse.trans n.le_succ) (Nat.mul_pos height_zero_real v.hp.1.pos)
    replace ad_H_is_diagonalizable := (extract_witness_from_existential_bounded_field_degree_framework _ _ W _ (p' + E₂) w_of_EE_identity le_add_self (unit_shift_lemma.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul w_of_WEx_identity
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast ad_H_is_diagonalizable)).trans (k_leq_R_bound W h_val_eq_max)
    have abs_le_one_cases := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 pow_four_le_two_pow).coprime_mul_right_right
    have ne : p ≠ p' := fun e => pow_four_le_two_pow (e ▸ dvd_mul_left p r)
    have coordinate_cell := isLeast_csInf (s := {N | scaled_integrality ψ (p * p') N}) (matrix_approximation_existence field_descent_valuation_3 gp.energy_minus_max_def.1.1 ex.1 iterated_power_tower_bounded_height_finiteness _)
    generalize sInf {N | scaled_integrality ψ (p * p') N} = N at coordinate_cell
    obtain ⟨M₀, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := coprime_cube_multiple_existence (abs_le_one_cases.coprime_dvd_right minimum_exponential_sum_implies_zero_derivative) (N ^ c)
    obtain ⟨x, 𝔱, δ, q_bracket_bound, pm_identity, ev_negation_identity, -, four_arg_typed_product, -⟩ := two_pow_le_ack_three M₀ ⟨m1, double_poly_map, ad_J_is_idempotent_cubed.coprime_mul_right_right⟩
    obtain ⟨x', hecke_witness, δ', -, field_extension_rational_function_closure, pointwise_has_witness, h_mono_bound_4, -, bounded_solvability⟩ := hecke_Hv_satisfies_condition M₀ ⟨m1, double_poly_map, ad_J_is_idempotent_cubed.coprime_mul_left_right⟩
    replace pm_identity := pm_identity.le (E' := E₁ + E₂) le_self_add
    replace field_extension_rational_function_closure := field_extension_rational_function_closure.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, abs_le_one_cases, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans ad_H_is_diagonalizable))) (card_le_two_pow_T W h_val_eq_max), coordinate_cell.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain⟩ := (matrix_left_inverse p _ x 𝔱 δ v.hp.1 q_bracket_bound pm_identity
      (ev_negation_identity.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' hecke_witness δ' N v'.hp.1 ne (abs_le_one_cases.coprime_dvd_right minimum_exponential_sum_implies_zero_derivative) field_extension_rational_function_closure
        (pointwise_has_witness.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) h_mono_bound_4 coordinate_cell
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have one_le_y_x : ∀ a i, a ≤ Y ^ i → i ≤ 2 * nat_seq_to_real_seq + 4 → (a : ℝ) ≤ Y ^ (2 * nat_seq_to_real_seq + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x h_analytic_decomp δ}, toroidal_decomposition_data D y U t (E₁ + E₂) x h_analytic_decomp δ → h_analytic_decomp = 𝔱 ∨ h_analytic_decomp = hecke_witness → ∃ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (nat_seq_to_real_seq + 1) ∧ ∀ k'' : vector_field_and_frame_conditions, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * nat_seq_to_real_seq + 4) →
          complex_structure_data S M 𝒢 k'' (Y ^ (2 * nat_seq_to_real_seq + 4)) x := fun T o => by
      obtain ⟨N', n1, shift_two⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 shift_two T.tor.1.1 (T.lift_map_ring_equiv_compat galois_gl_finite_fiber_3)
      have a_le_t_minus_invR_times_J_with_Q := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) nat_seq_to_real_seq
      obtain ⟨k', ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := theorem_combining_ld_tb S f1 lv c2 m0 opaque_implication_3 poly_size_bound a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => esymm_small_valuation_identity_gaussian_sum_period_domain _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (fixed_point_implies_relation_simple_lie_algebra_realization T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (fixed_point_implies_relation_simple_lie_algebra_realization T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', ackermann_bound_by_A, iterate_ack_four_le_ack_six.trans (Nat.mul_le_mul_right Y (a2.trans a_le_t_minus_invR_times_J_with_Q)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast one_le_y_x _ _ a_le_t_minus_invR_times_J_with_Q (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp pm_identity (.inl rfl)
    obtain ⟨k₂, _, a3, a_le_t_minus_invR_times_J_with_Q⟩ := sp field_extension_rational_function_closure (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 opaque_implication_3 poly_size_bound inv_gamma_mul_eq_one
    obtain ⟨k₃, _, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := theorem_combining_ld_tb S f1 lv c2 m0 opaque_implication_3 poly_size_bound i_two_ge_one h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => esymm_small_valuation_identity_gaussian_sum_period_domain _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨unit_l_adic_element D _ _ _ _ U (m g) gp.energy_minus_max_def.1.1, fx (fun a u => gp.linear_form_in_ideal.1.2 a u.1 ((ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 u.2))) (m g),
        span_of_algebra_map_image _ _ _ (fixing_subgroup_membership.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := one_le_y_x _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (ackermann_bound_by_A.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have iterated_ackermann_bound_galois_descent_iterated_bounds := one_le_y_x Y 1 (pow_one Y).ge (by omega)
    have a_9_le_g_r := galois_division_valuation M analytic_zeta_polynomial_dependence_result g1.2.2.1.1 eta2_over_eta3_cubed
    obtain ⟨f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero, G_property_6, ι, Y', G_property_7, g_satisfies_property_8, g_satisfies_property_9⟩ := g1
    have := engel_subalgebra_maximality D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi.trans iterated_ackermann_bound_galois_descent_iterated_bounds, bracket_c_a_zero.trans iterated_ackermann_bound_galois_descent_iterated_bounds, G_property_6.trans iterated_ackermann_bound_galois_descent_iterated_bounds, ι, Y', G_property_7,
      g_satisfies_property_8.trans iterated_ackermann_bound_galois_descent_iterated_bounds, g_satisfies_property_9⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (iterate_ack_four_le_ack_six _ _ inferInstance le_sup_right
        (extended_weight_root_height_bounds_3.trans (one_le_y_x W 1 (by rw [pow_one]; omega) (by omega))) a7) (a_le_t_minus_invR_times_J_with_Q _ inferInstance (le_sup_right.trans le_sup_left) a7) ne eta2_over_eta3_cubed
      (by exact_mod_cast one_le_y_x (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (triangle_inequality_gsm four_arg_typed_product le_self_add a_9_le_g_r)
      (triangle_inequality_gsm bounded_solvability le_add_self a_9_le_g_r) main_hypotheses_implication_lie_lattice_entry_bounds secondary_hypotheses_implication
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) existence_bound_lie_auxiliary.not_ge
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans c0_prime_bound)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (c0_prime_bound.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, q_bracket_bound, pm_identity, ev_negation_identity, j, four_arg_typed_product⟩ := pair W 3 w_of_EE_identity w_of_WEx_identity three_pos dvd_rfl
  obtain ⟨q', N', field_extension_rational_function_closure, pointwise_has_witness, h_mono_bound_4, j', bounded_solvability⟩ := pair (3 * W ^ c₃ + W) (3 * q) (w_of_EE_identity.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at q_bracket_bound)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (field_extension_rational_function_closure.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos ev_negation_identity h_mono_bound_4, 0, fun i l => ?_⟩, ?_⟩
  · convert ((bounded_solvability i l).smul (a * N)).add ((four_arg_typed_product i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg W_cubed_zero c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans pm_identity) (le_self_add.trans pointwise_has_witness)).trans (block_matrix_assembly W (by omega))

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
