import Proofs.galois_bilinear_intertwining
import Proofs.integral_matrix_powers

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.LT.A filtration_structure_module_map_teichmuller_2 Complex Filter Topology
open frobenius_lift_framework (graded_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {l : ℕ} {𝔱 : nat_le_mul_class D.n} {H : graded_structure D.n l} {P : sq_matrix D.n ℂ} {σ τ : fixed_weight_structure} {i j k o o' : Fin D.n} {x : vec_2 D.n ℂ}

variable (P σ i j) in
abbrev respects_quadratic_scaling : Prop := (P⁻¹ * P.map σ) i j ≠ 0
variable (P x) in
def integral_matrix_structure : Prop := ∀ σ : fixed_weight_structure, S σ (P *ᵥ x) = P *ᵥ x
theorem s_sigma_fixes_basis_vector_j : S σ (prime_bound j) = prime_bound j := funext fun i => show σ (prime_bound j i) = _ by by_cases e : i = j <;> simp [e]
theorem weight_uniqueness_valuation_embedding_lifting (s : Std H) {ν h h'} (a : derivation_basis_structure H ν h) (b : derivation_basis_structure H ν h') : h = h' :=
  sub_eq_zero.1 (vanishing_eval_implies_zero s (sub_mem a.1 b.1) fun i _ _ => by rw [map_sub, a.2, b.2, sub_self])
theorem commutes_with_s_sigma (c : x ∈ kernel_zero_submodule H) : property_z_monotone_in_R H i (S σ x) = σ (property_z_monotone_in_R H i x) := smul_left_injective ℂ (weight_vector_nonzero_valuation_embedding_lifting (i := i)) (by
  simp only [← bilinear_on_weight_vector (galois_preserves_lattice_membership_valuation_embedding_lifting σ c)]
  rw [← s_sigma_fixes_basis_vector_j (σ := σ), ← s_preserves_b, bilinear_on_weight_vector c, s_smul_compat])
theorem s_sigma_fixes_h (s : Std H) {ν h} (a : derivation_basis_structure H ν h) : S σ h = h := weight_uniqueness_valuation_embedding_lifting s ⟨galois_preserves_lattice_membership_valuation_embedding_lifting σ a.1, fun i => by rw [commutes_with_s_sigma a.1, a.2, map_intCast]⟩ a
namespace main_structure_graded_algebra_evaluation_complex
variable (d : main_structure_graded_algebra_evaluation_complex D 𝔱 H P)
include d
theorem iterated_power_tower_bounded_height_finiteness (σ x) : S σ (P *ᵥ x) = P *ᵥ (P⁻¹ * P.map σ) *ᵥ S σ x := by rw [← mulVec_mulVec, d.int_to_real_add_hom, s_matrix_compat]
theorem p_mul_v_basis_j_nonzero : P *ᵥ prime_bound j ≠ 0 := fun z => weight_vector_nonzero_valuation_embedding_lifting (by rw [← d.tower_10_pow_100 (prime_bound _), z, mulVec_zero])
theorem inj : Function.Injective P.mulVec := mulVec_injective_of_isUnit d.un
theorem v_implies_w_condition {c : ℂ} (e : S σ (P *ᵥ prime_bound j) = c • P *ᵥ prime_bound i) : respects_quadratic_scaling P σ i j := fun z => s_nonzero_preservation (σ := σ) d.p_mul_v_basis_j_nonzero (by
  have := congrFun (d.inj ((d.iterated_power_tower_bounded_height_finiteness σ _).symm.trans (e.trans (mulVec_smul _ _ _).symm))) i
  rw [s_sigma_fixes_basis_vector_j, mulVec_single_one, col_apply, z] at this
  rw [e, show c = 0 by simpa using this.symm, zero_smul])
theorem nonzero_entry_gives_eigenvector_relation (r : respects_quadratic_scaling P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ prime_bound j) = (P⁻¹ * P.map σ) i j • P *ᵥ prime_bound i := by
  rw [d.iterated_power_tower_bounded_height_finiteness, s_sigma_fixes_basis_vector_j, (d.sj σ).vec_single_of_vanishing r ((d.sj σ).nonzero_weight_reflects_from_H0 r f), mulVec_smul]
theorem exists_equivalence_x (σ j) : ∃ i, respects_quadratic_scaling P σ i j := by
  by_contra! f
  exact s_nonzero_preservation (σ := σ) (d.p_mul_v_basis_j_nonzero (j := j)) (by rw [d.iterated_power_tower_bounded_height_finiteness, s_sigma_fixes_basis_vector_j, show _ *ᵥ prime_bound j = 0 from funext fun i => by simpa using f i, mulVec_zero])
theorem relation_index_uniqueness (r : respects_quadratic_scaling P σ i j) (r' : respects_quadratic_scaling P σ k j) (f : H.wt j ≠ 0) : i = k := H.one _ _ ((d.sj σ).weight_preservation_under_Q r r' rfl) ((d.sj σ).nonzero_weight_reflects_from_H0 r f)
theorem relation_transitivity_transition_matrix_eigenspace (r : respects_quadratic_scaling P σ i j) (r' : respects_quadratic_scaling P τ j k) (f : H.wt k ≠ 0) : respects_quadratic_scaling P (τ.trans σ) i k := d.v_implies_w_condition (by
  rw [← s_composition, d.nonzero_entry_gives_eigenvector_relation r' f, s_smul_compat, d.nonzero_entry_gives_eigenvector_relation r ((d.sj τ).nonzero_weight_reflects_from_H0 r' f), smul_smul])
theorem relation_symmetry_transition_matrix_eigenspace (r : respects_quadratic_scaling P σ i j) (f : H.wt j ≠ 0) : respects_quadratic_scaling P σ.symm j i := d.v_implies_w_condition (c := (σ.symm ((P⁻¹ * P.map σ) i j))⁻¹) (by
  rw [← s_symm_inverse_right σ (P *ᵥ prime_bound j), d.nonzero_entry_gives_eigenvector_relation r f, s_smul_compat, inv_smul_smul₀ ((map_ne_zero _).2 r)])
theorem constraint_set_reflexive_at_fixed_point (e : P.map σ = P) : respects_quadratic_scaling P σ j j := by simp [respects_quadratic_scaling, e, d.p_lifts_to_ring]
theorem rational_matrix_to_real_group (a : vec_2 D.n ℚ) : integral_matrix_structure P (P⁻¹ *ᵥ unit_conjugate (int_to_rat_coe a)) := fun σ => by rw [d.int_to_real_add_hom, ← LT.embedding_equals_composition_map]; exact LT.sigma_fixes_rational_matrices σ a
theorem evaluation_equivariance_under_constraint (a : integral_matrix_structure P x) (c : x ∈ kernel_zero_submodule H) (r : respects_quadratic_scaling P σ i j) : σ (property_z_monotone_in_R H j x) = property_z_monotone_in_R H i x := by
  rw [← commutes_with_s_sigma c, (d.sj σ).matrix_eq_entrywise (galois_preserves_lattice_membership_valuation_embedding_lifting σ c) r, d.inj ((d.iterated_power_tower_bounded_height_finiteness σ x).symm.trans (a σ))]
theorem action_on_basis_vectors (a : integral_matrix_structure P x) (r : respects_quadratic_scaling P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ (x j • prime_bound j)) = P *ᵥ (x i • prime_bound i) := by
  obtain ⟨V, w⟩ := (d.sj σ).index_map_apply
  rw [mulVec_smul, s_smul_compat, d.nonzero_entry_gives_eigenvector_relation r f, smul_smul, mulVec_smul, ← congrFun (d.inj ((d.iterated_power_tower_bounded_height_finiteness σ x).symm.trans (a σ))) i, mul_comm]
  exact congrArg (· • _) (Finset.sum_eq_single (f := fun b => (P⁻¹ * P.map σ) i b * σ (x b)) j (fun b _ u => mul_eq_zero_of_left (not_not.1 fun z => u
    (H.one _ _ ((w _ _ r).trans (w _ _ z).symm) f).symm) _) fun u => (u (Finset.mem_univ _)).elim).symm
theorem star_negation_on_restricted_hom_image {y} (m : y ∈ real_span_lie 𝔱) : star (property_z_monotone_in_R H j (P⁻¹ *ᵥ unit_conjugate y)) = -property_z_monotone_in_R H j (P⁻¹ *ᵥ unit_conjugate y) :=
  (LT.ad_L_anticommutes_with D.mem (real_embed_injective ((real_embed_preserves_ad _ _).trans ((M.bilinear_form_vanishes_on_special_set d.tower_one_lower_bound _ (M.maps_into d.tower_one_lower_bound.1.2.2) _ (M.maps_into m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 d.p_mul_v_basis_j_nonzero (by
      conv_lhs => rw [← d.int_to_real_add_hom (unit_conjugate y)]
      rw [← b_eq_ad_mul_vec, ← d.homogenize_with_none, bilinear_on_weight_vector (d.action_preserves_C (M.maps_into m)), mulVec_smul])
theorem relation_from_weight_cancellation (f : H.wt j ≠ 0) (e : H.wt j + H.wt k = 0) : respects_quadratic_scaling P matrix_conjugate k j := by
  obtain ⟨i, r⟩ := d.exists_equivalence_x matrix_conjugate j
  obtain ⟨y, m, -, u⟩ := at_4 d.σ
  have := M.span_le_iff (W := LinearMap.eqLocus (property_z_monotone_in_R H k ∘ₗ P⁻¹.mulVecLin) (property_z_monotone_in_R H i ∘ₗ P⁻¹.mulVecLin)) (fun t b => by
    have c := d.action_preserves_C (M.maps_into (coe_mem_real_span b))
    rw [LT.embedding_equals_composition_map]
    exact (liouville_property_negation d.σ c e).trans ((d.star_negation_on_restricted_hom_image (coe_mem_real_span b)).symm.trans (d.evaluation_equivariance_under_constraint (d.rational_matrix_to_real_group t) c r))) ((d.eval_shift_hom y).2 m)
  rwa [H.one _ _ (u k i (by simpa only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, d.tower_10_pow_100] using this)) (differential_order.wt_sum_zero_ne_zero e f)]
theorem nonvanishing_evaluation_existence : ∃ a ∈ 𝔱, ∀ o, H.wt o ≠ 0 → property_z_monotone_in_R H o (P⁻¹ *ᵥ unit_conjugate (int_to_rat_coe a)) ≠ 0 := by
  obtain ⟨y, m, u, -⟩ := at_4 d.σ
  obtain ⟨a, b⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun o : {o // H.wt o ≠ 0} =>
    LinearMap.ker (((property_z_monotone_in_R H o.1 ∘ₗ P⁻¹.mulVecLin).restrictScalars ℚ) ∘ₗ LT.rational_to_complex_matrix_embedding _ ∘ₗ 𝔱.subtype)) fun o z => u o.1 o.2 (by
      have := M.span_le_iff (W := LinearMap.ker (property_z_monotone_in_R H o.1 ∘ₗ P⁻¹.mulVecLin)) (fun t b => LinearMap.mem_ker.2 (LinearMap.congr_fun (LinearMap.ker_eq_top.1 z) ⟨t, b⟩ :)) ((d.eval_shift_hom y).2 m)
      simpa only [LinearMap.mem_ker, LinearMap.comp_apply, mulVecLin_apply, d.tower_10_pow_100] using this)
  exact ⟨a, a.2, fun o f z => b ⟨o, f⟩ (LinearMap.mem_ker.2 (show property_z_monotone_in_R H o (P⁻¹ *ᵥ LT.rational_to_complex_matrix_embedding _ a.1) = 0 by rwa [LT.embedding_equals_composition_map]))⟩
variable {s : Finset (Fin D.n)} {op m ν h}
theorem jet_universe_contains_special_set (ite_choice : ∀ o, H.wt o ≠ 0 → ∃ W, is_ad_invariant D.L W ∧ P *ᵥ prime_bound o ∈ W ∧ ∀ σ, (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧
      S σ (P *ᵥ prime_bound o) = c • P *ᵥ prime_bound o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ prime_bound o)) z = 0) (r : paired_weight_structure H ∅ op m ν h) (f : H.wt k ≠ 0) :
    ∃ s, paired_weight_structure H s op m ν h ∧ k ∈ s ∧ ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, respects_quadratic_scaling P σ a k := by
  classical
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ, differential_order.PerfectoidData H ⊤ ρ ∧ 0 < H.wt k ⬝ᵥ ρ := (differential_order.all_ones_satisfies_weight_condition d.σ k f (AddSubgroup.mem_top _)).lt_or_gt.elim
    (fun a => ⟨_, (differential_order.all_ones_satisfies_weight_condition d.σ).neg_2, by rwa [dotProduct_neg, neg_pos]⟩) fun a => ⟨_, differential_order.all_ones_satisfies_weight_condition d.σ, a⟩
  have cl : ∀ a b, (∃ σ, respects_quadratic_scaling P σ a k) → b = a ∨ b = op a → ∃ σ, respects_quadratic_scaling P σ b k := fun a b ⟨σ, u⟩ e => e.elim (fun e => ⟨σ, e ▸ u⟩) fun e =>
    have g := (d.sj σ).nonzero_weight_reflects_from_H0 u f
    ⟨_, d.relation_transitivity_transition_matrix_eigenspace (d.relation_from_weight_cancellation g (e ▸ (r.matrix_block_embedding a g).weight_inverse_exists)) u f⟩
  have pm : ∀ a b, H.wt a ≠ 0 → b = a ∨ b = op a → H.wt b = H.wt a ∨ H.wt b = -H.wt a := fun a b g e =>
    e.imp (congrArg _) fun e : b = op a => e ▸ (r.matrix_block_embedding a g).neg_2
  refine ⟨Finset.univ.filter fun o => (∃ σ, respects_quadratic_scaling P σ o k) ∧ 0 < H.wt o ⬝ᵥ ρ, ⟨r.σ, r.matrix_block_embedding, r.co, fun o u => differential_order.wt_dot_nu_ne_zero_implies_wt_ne_zero (Finset.mem_filter.1 u).2.2.ne',
    fun o u o' u' ne a b v idempotent_commutes_with_a eb' => ?_⟩, by simpa [r2] using ⟨_, d.constraint_set_reflexive_at_fixed_point (σ := .refl ℂ) rfl⟩, fun a =>
      ⟨fun ⟨o, u, e⟩ => cl o a (Finset.mem_filter.1 u).2.1 e, fun ⟨σ, u⟩ => ?_⟩⟩
  · obtain ⟨-, u, p⟩ := Finset.mem_filter.1 u
    obtain ⟨-, u', p'⟩ := Finset.mem_filter.1 u'
    obtain ⟨σ, twisted_action_on_triple⟩ := cl o a u idempotent_commutes_with_a
    obtain ⟨τ, ub⟩ := cl o' b u' eb'
    have g := (d.sj τ).nonzero_weight_reflects_from_H0 ub f
    have t := d.relation_transitivity_transition_matrix_eigenspace twisted_action_on_triple (d.relation_symmetry_transition_matrix_eigenspace ub f) g
    obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := ite_choice b g
    rcases W_cubed_zero (τ.symm.trans σ) with ⟨c, z, e, w⟩ | w
    · obtain rfl := d.relation_index_uniqueness t (d.v_implies_w_condition w) g
      have e' : H.wt a = H.wt b ∨ H.wt a = -H.wt b := e.imp (congrArg _) eq_neg_of_add_eq_zero_right
      refine (ne (H.one _ _ (Or.resolve_right (b := H.wt o = -H.wt o') ?_ fun q => ?_) (differential_order.wt_dot_nu_ne_zero_implies_wt_ne_zero p.ne'))).elim
      · rcases pm _ _ (differential_order.wt_dot_nu_ne_zero_implies_wt_ne_zero p.ne') idempotent_commutes_with_a with e1 | e1 <;> rcases pm _ _ (differential_order.wt_dot_nu_ne_zero_implies_wt_ne_zero p'.ne') eb' with e2 | e2 <;>
          simpa [e1, e2, neg_eq_iff_eq_neg, or_comm] using e'
      · rw [q, neg_dotProduct] at p; omega
    · have := w _ (b_antisymmetric (P *ᵥ prime_bound b) (P *ᵥ v) ▸ neg_mem (w_of_EE_identity _ _ w_of_WEx_identity))
      rw [d.nonzero_entry_gives_eigenvector_relation t g, map_smul, LinearMap.smul_apply, ← d.homogenize_with_none, ← d.homogenize_with_none] at this
      exact d.inj (((smul_eq_zero.1 this).resolve_left t).trans (mulVec_zero _).symm)
  · have g := (d.sj σ).nonzero_weight_reflects_from_H0 u f
    have c := r.matrix_block_embedding a g
    rcases (r1 a g (AddSubgroup.mem_top _)).lt_or_gt with e | e
    · exact ⟨op a, Finset.mem_filter.2 ⟨Finset.mem_univ _, cl a _ ⟨σ, u⟩ (.inr rfl), by rwa [c.neg_2, neg_dotProduct, neg_pos]⟩,
        .inr (H.one _ _ (by rw [(r.matrix_block_embedding _ c.weight_at_j_nonzero).neg_2, c.neg_2, neg_neg]) g)⟩
    · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨σ, u⟩, e⟩, .inl rfl⟩
variable (r : paired_weight_structure H s op m ν h)
include r
theorem orbit_invariant_relations {x₀ y : vec_2 D.n ℂ} (a₀ : integral_matrix_structure P x₀) (c : x₀ ∈ kernel_zero_submodule H) (a : integral_matrix_structure P y) (u : o ∈ s) (u' : o' ∈ s) (e : respects_quadratic_scaling P σ o' o ∨ respects_quadratic_scaling P σ (op o') o) :
    S σ (P *ᵥ (property_z_monotone_in_R H o x₀ • h o)) = P *ᵥ (property_z_monotone_in_R H o' x₀ • h o') ∧
    S σ (P *ᵥ (y o • prime_bound o + y (op o) • prime_bound (op o))) = P *ᵥ (y o' • prime_bound o' + y (op o') • prime_bound (op o')) ∧
    σ (property_z_monotone_in_R H o x₀) ^ 2 = property_z_monotone_in_R H o' x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = m o' / 2 * y o' * y (op o') := by
  have c0 := r.matrix_block_embedding o (r.scaling_factor_existence o u)
  have k : ∀ {a b μ ν' h'}, weight_pair_condition H a b μ ν' → derivation_basis_structure H ν' h' → respects_quadratic_scaling P σ a o → S σ (P *ᵥ (property_z_monotone_in_R H o x₀ • h o)) = P *ᵥ (property_z_monotone_in_R H a x₀ • h') ∧
      S σ (P *ᵥ (y o • prime_bound o + y (op o) • prime_bound (op o))) = P *ᵥ (y a • prime_bound a + y b • prime_bound b) ∧
      σ (property_z_monotone_in_R H o x₀) ^ 2 = property_z_monotone_in_R H a x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = μ / 2 * y a * y b := fun {a' b μ ν' h'} c1 co e => by
    have matrix_right_inverse : S σ (P *ᵥ h o) = P *ᵥ h' := by rw [d.iterated_power_tower_bounded_height_finiteness, s_sigma_fixes_h d.σ (r.co o), (d.sj σ).equiv_map_vec_action e c1 c0 co (r.co o)]
    have matrix_left_inverse := d.action_on_basis_vectors a e c0.hi_expand
    have unit_shift_lemma := d.action_on_basis_vectors a ((d.sj σ).weight_inverse_exists e c1.hi_expand c1.weight_inverse_exists c0.weight_inverse_exists) c0.weight_at_j_nonzero
    have pair_four_eq_neg_2 := s_preserves_b (L := D.L) σ (P *ᵥ (y o • prime_bound o)) (P *ᵥ (y (op o) • prime_bound (op o)))
    simp only [matrix_left_inverse, unit_shift_lemma, ← d.homogenize_with_none _ _, map_smul (B H.L), map_smul (B H.L _), LinearMap.smul_apply, r.eval_shifted u, bilinear_form_on_weight_vectors_formula d.σ c1 co, smul_smul] at pair_four_eq_neg_2
    rw [mulVec_smul, s_smul_compat, matrix_right_inverse, ← mulVec_smul] at pair_four_eq_neg_2
    have K_difference_in_span := congrArg (property_z_monotone_in_R H a') (d.inj pair_four_eq_neg_2)
    rw [map_smul, map_smul, co.2, c1.two] at K_difference_in_span
    refine ⟨by rw [mulVec_smul, s_smul_compat, matrix_right_inverse, d.evaluation_equivariance_under_constraint a₀ c e, mulVec_smul], by rw [mulVec_add, map_add, matrix_left_inverse, unit_shift_lemma, mulVec_add],
      by rw [d.evaluation_equivariance_under_constraint a₀ c e], ?_⟩
    convert smul_left_injective ℂ (by norm_num) K_difference_in_span using 1
    exacts [congrArg _ (by ring), by ring]
  have c1 := r.matrix_block_embedding o' (r.scaling_factor_existence o' u')
  refine e.elim (k c1 (r.co o')) fun e => ?_
  have := k c1.symm (h' := -h o') ⟨neg_mem (r.co o').1, fun i => by rw [map_neg, (r.co o').2, dotProduct_neg, Int.cast_neg]⟩ e
  rwa [liouville_property_negation d.σ c c1.weight_inverse_exists, neg_smul_neg, neg_sq, add_comm (y (op o') • _), mul_right_comm _ (y (op o'))] at this
theorem Z_satisfies_relation {a₀} {y : vec_2 D.n ℂ} (m₀ : a₀ ∈ 𝔱) (n₀ : ∀ o ∈ s, property_z_monotone_in_R H o (P⁻¹ *ᵥ unit_conjugate (int_to_rat_coe a₀)) ≠ 0) (a : integral_matrix_structure P y) : ∀ᶠ ε : ℝ in 𝓝 0,
    ∃ y₁ ∈ D.X, ∃ z : Fin D.n → ℂ, (∀ o ∈ s, z o ^ 2 = property_z_monotone_in_R H o (P⁻¹ *ᵥ unit_conjugate (int_to_rat_coe a₀)) ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      unit_conjugate y₁ = P *ᵥ (P⁻¹ *ᵥ unit_conjugate D.y₀ + ∑ o ∈ s, (property_z_monotone_in_R H o (P⁻¹ *ᵥ unit_conjugate D.y₀) / 2) •
        ((z o)⁻¹ • (property_z_monotone_in_R H o (P⁻¹ *ᵥ unit_conjugate (int_to_rat_coe a₀)) • h o + (ε * y o) • prime_bound o + (ε * y (op o)) • prime_bound (op o)) - h o)) := by
  have c := d.action_preserves_C (M.maps_into (coe_mem_real_span m₀))
  have i0 := fun o => d.star_negation_on_restricted_hom_image (j := o) (coe_mem_real_span m₀)
  have h_cond_p0_prime := d.rational_matrix_to_real_group a₀
  generalize P⁻¹ *ᵥ unit_conjugate (int_to_rat_coe a₀) = x₀ at *
  have t := fun o u => d.orbit_invariant_relations r h_cond_p0_prime c a u u (.inr (d.relation_from_weight_cancellation (r.scaling_factor_existence o u) (r.matrix_block_embedding o (r.scaling_factor_existence o u)).weight_inverse_exists))
  choose! K hK using fun o u => exp_action_on_X (t o u).1
  choose! R hR using fun o u => exp_action_on_X (t o u).2.1
  choose! w hw using fun o u => conj_eq_iff_real.1 (show starRingEnd ℂ (m o / 2 * y o * y (op o) / property_z_monotone_in_R H o x₀ ^ 2) = _ by
    rw [map_div₀, map_pow]; exact congrArg₂ _ (t o u).2.2.2 (t o u).2.2.1)
  choose b hb using fun o => conj_eq_iff_real.1 (show starRingEnd ℂ (property_z_monotone_in_R H o (P⁻¹ *ᵥ unit_conjugate D.y₀) / property_z_monotone_in_R H o x₀) = _ by
    rw [map_div₀, starRingEnd_apply, starRingEnd_apply, i0, d.star_negation_on_restricted_hom_image d.tower_one_lower_bound.1.2.2, neg_div_neg_eq])
  let f : ℝ → vec_2 D.n ℝ := fun ε => D.y₀ + ∑ o ∈ s, (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)
  have f_i_nonzero : f 0 = D.y₀ := by simp [f]
  have cf : ∀ ε, (∀ o, 0 < 1 + ε ^ 2 * w o) → ContinuousAt f ε := fun ε p => continuousAt_const.add (tendsto_finset_sum _ fun o _ => by
    have := (Real.sqrt_pos.2 (p o)).ne'
    exact show ContinuousAt (fun ε : ℝ => (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)) ε by fun_prop (disch := assumption))
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ o, 0 < 1 + ε ^ 2 * w o := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simp)
  have k : ∀ ε : ℝ, (∀ o, 0 < 1 + ε ^ 2 * w o) → (∀ o ∈ s, (property_z_monotone_in_R H o x₀ * √(1 + ε ^ 2 * w o)) ^ 2 = property_z_monotone_in_R H o x₀ ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      unit_conjugate (f ε) = P *ᵥ (P⁻¹ *ᵥ unit_conjugate D.y₀ + ∑ o ∈ s, (property_z_monotone_in_R H o (P⁻¹ *ᵥ unit_conjugate D.y₀) / 2) •
        ((property_z_monotone_in_R H o x₀ * √(1 + ε ^ 2 * w o))⁻¹ • (property_z_monotone_in_R H o x₀ • h o + (ε * y o) • prime_bound o + (ε * y (op o)) • prime_bound (op o)) - h o)) := fun ε p =>
    ⟨fun o u => by
      rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (p o).le, (div_eq_iff (pow_ne_zero 2 (n₀ o u))).1 (hw o u)]; push_cast; ring, by
      rw [mulVec_add, d.int_to_real_add_hom, mulVec_sum, show unit_conjugate (f ε) = unit_conjugate D.y₀ + ∑ o ∈ s, (b o / 2 : ℂ) • ((√(1 + ε ^ 2 * w o) : ℂ)⁻¹ •
        (unit_conjugate (K o) + (ε : ℂ) • unit_conjugate (R o)) - unit_conjugate (K o)) from funext fun i => by simp [f, unit_conjugate]]
      refine congrArg _ (Finset.sum_congr rfl fun o u => ?_)
      have := n₀ o u
      have : (√(1 + ε ^ 2 * w o) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (p o)).ne'
      simp only [hK o u, hR o u, (div_eq_iff (n₀ o u)).1 (hb o), mulVec_add, mulVec_sub, mulVec_smul]
      match_scalars <;> field_simp⟩
  obtain ⟨δ, δ0, e2⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and ((cf 0 fun o => by simp).eventually (f_i_nonzero ▸ E.p_adic_complete_regular.neg_identity_times_scalar_posdef_near D.mem)))
  refine eventually_of_mem (Metric.ball_mem_nhds 0 δ0) fun ε u => ⟨f ε, ?_, _, k ε (e2 ε u).1⟩
  refine ((convex_ball 0 δ).isPreconnected.image f fun ε u => (cf ε (e2 ε u).1).continuousWithinAt).subset_connectedComponentIn
    ⟨0, Metric.mem_ball_self δ0, f_i_nonzero⟩ ?_ ⟨ε, u, rfl⟩
  rintro _ ⟨ε, u, rfl⟩
  obtain ⟨p, q⟩ := e2 ε u
  obtain ⟨g, g1, g2⟩ := r.compose_power_map (A := ⊤) (Ψ := Set.univ) (property_z_monotone_in_R H · x₀) (ε * y ·) (fun o => property_z_monotone_in_R H o x₀ * √(1 + ε ^ 2 * w o)) fun o v =>
    have := Real.sqrt_pos.2 (p o)
    ⟨trivial, trivial, mul_ne_zero (n₀ o v) (ofReal_ne_zero.2 this.ne'), by
      rw [← mul_add_one]; exact mul_ne_zero (n₀ o v) (by exact_mod_cast (add_pos this one_pos).ne'),
      ((k ε p).1 o v).trans (by ring), trivial, trivial⟩
  have property_N := (H_satisfies_conditions d.σ).1.G_is_in_domain (U_le_G (Λ := ⊤) g1)
  have lm := (d.homogenize_with_none.mul (bilinear_intertwine_iff_adjoint.2 property_N.2)).mul (d.homogenize_with_none.action_preserves_membership d.r)
  refine ⟨Matrix.map_injective ofReal_injective (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ from ?_), q⟩
  rw [map_pow, map_neg, show ofRealHom.mapMatrix (ad D.L ℝ (f ε)) = _ from (ad_complex_lifts_real _).symm, (k ε p).2,
    ← g2 _ (d.action_preserves_C (M.maps_into d.tower_one_lower_bound.1.2.2)), mulVec_mulVec, mulVec_mulVec]
  refine ext_iff_mulVec.2 fun v => ?_
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((d.un.mul property_N.1).mul (IsUnit.of_mul_eq_one _ d.p_lifts_to_ring)) v
  simp only [pow_three, ← mulVec_mulVec _ (ad _ _ _), neg_mulVec, ← b_eq_ad_mul_vec, ← lm _ _, M.abs_le_one_cases, mulVec_neg]
end main_structure_graded_algebra_evaluation_complex
theorem proportional_entries_from {s op m ν h} (r : paired_weight_structure H s op m ν h) {P' : sq_matrix D.n ℂ} (a : lifting_condition_integrality_embedding_bounded H.L D.L P) (e : P * P' = 1) (ζ : Fin D.n → ℂˣ)
    (k : ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ, S σ (P *ᵥ h o) = ((ε : ℤ) : ℂ) • P *ᵥ h o' ∧ σ (ζ o) = (ζ o' ^ (ε : ℤ)).1) :
    (P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P').map σ =
      P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P' := by
  choose! f f1 ε f2 l_fixes_vector_c using k
  have t : ∀ o ∈ s, ∀ i j, (P' * P.map σ) i j ≠ 0 → H.wt j ⬝ᵥ ν o = ε o * H.wt i ⬝ᵥ ν (f o) := fun o u i j z => Int.cast_injective (α := ℂ) (by
    have := bilinear_intertwine_iff_adjoint.1 ((a.action_preserves_membership e).mul (a.map σ)) (h o)
    rw [← mulVec_mulVec, ← s_sigma_fixes_h (σ := σ) r.σ (r.co o), ← s_matrix_compat, f2 o u, s_sigma_fixes_h r.σ (r.co o), mulVec_smul, mulVec_mulVec, mul_eq_one_comm.1 e,
      one_mulVec, ad_smul_linear_bilinear_symplectic_bounds, ad_is_diagonal_on_kernel (r.co _).1, ad_is_diagonal_on_kernel (r.co _).1, ← diagonal_smul] at this
    simpa only [(r.co _).2, Pi.smul_apply, smul_eq_mul, Int.cast_mul] using inner_product_identity.1 this i j z)
  have e' : P.map σ * P'.map σ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have inj : ∀ o ∈ s, ∀ o' ∈ s, f o = f o' → o = o' := fun o u o' u' z => by_contra fun ne => by
    obtain ⟨i, b⟩ := differential_order.invertible_matrix_nonzero_column (g := P' * P.map σ) (g' := P'.map σ * P) (by
      rw [mul_assoc, ← mul_assoc (P.map σ), e', one_mul, mul_eq_one_comm.1 e]) o
    have t1 := t o u i o b
    have t2 := t o' u' i o b
    rw [r.dot_product u u' ne, ← z] at t2
    rw [(r.matrix_block_embedding o (r.scaling_factor_existence o u)).two, (mul_eq_zero.1 t2.symm).resolve_left (ε o').ne_zero] at t1
    omega
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), ← one_mul (P.map σ), ← e, mul_assoc P, mul_assoc P, inner_product_identity.2 fun i j z => ?_,
    mul_assoc, mul_assoc, mul_assoc, e', mul_one, mul_assoc]
  simp only [Units.coe_prod, map_prod]
  refine Finset.prod_bij (fun o _ => f o) f1 inj (fun b u => ?_) fun o u => ?_
  · obtain ⟨o, v, z⟩ := Finset.surj_on_of_inj_on_of_card_le (fun o _ => f o) f1 (fun o o' u u' => inj o u o' u') le_rfl b u
    exact ⟨o, v, z.symm⟩
  · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, l_fixes_vector_c o u, ← Units.val_zpow_eq_zpow_val, ← _root_.zpow_mul, t o u i j z, ← mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
