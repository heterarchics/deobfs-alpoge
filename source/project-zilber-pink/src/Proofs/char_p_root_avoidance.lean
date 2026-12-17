import Proofs.valuation_embedding_lifting_5
import Proofs.weight_uniqueness_lifting

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.LT.A filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A Complex IsLocalRing
open frobenius_lift_framework (graded_structure)
open differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius)
open matrix_degree_bounded (le_pow_base_bound transpose_2 multiplier_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {l p : ℕ} {𝔱 T : nat_le_mul_class D.n} {H : graded_structure D.n l} {P : sq_matrix D.n ℂ} {k : Fin D.n} {θ : sq_matrix D.n ℚ}

theorem linear_map_norm_smul (x) : unit_conjugate (matrix_degree_bounded.transpose_2 θ x) = le_pow_base_bound θ *ᵥ unit_conjugate x := funext fun i => by simp [le_pow_base_bound, matrix_degree_bounded.transpose_2, unit_conjugate, mulVec, dotProduct]
theorem unit_action_trivial_on_fixed_points {u x} (h : x ∈ kernel_zero_submodule H) : diagonal_torus_element_root_group_frobenius H u *ᵥ x = x := funext fun i => by
  by_cases e : H.wt i = 0
  · simp [diagonal_torus_element_root_group_frobenius, mulVec_diagonal, e, differential_order.prod_pow_units_at_zero_equals_one]
  · simp [diagonal_torus_element_root_group_frobenius, mulVec_diagonal, h i e]
theorem map_q_matrix_injective {n} : Function.Injective (le_pow_base_bound (n := n)) := Matrix.map_injective Rat.cast_injective
theorem character_product_evaluation_formula {R ι : Type} [CommRing R] (s : Finset ι) (ζ : ι → Rˣ) (ν : ι → Fin l → ℤ) (w) :
    prod_pow_units (fun k => ∏ o ∈ s, ζ o ^ ν o k) w = ∏ o ∈ s, ζ o ^ (w ⬝ᵥ ν o) := by
  simp only [prod_pow_units, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun o _ => differential_order.prod_pow_const_eq_dot (ν o) w (ζ o))
theorem main_structure_graded_algebra_evaluation_complex.coefficient_true_branch {s op m ν h u w_measure} (d : main_structure_graded_algebra_evaluation_complex D 𝔱 H P) (r : paired_weight_structure H s op m ν h) (galois_span : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, respects_quadratic_scaling P σ a k)
    (f : H.wt k ≠ 0) (hT : cons_bit T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ prime_bound o ∨ v = P *ᵥ prime_bound (op o)})
    (a : le_pow_base_bound θ * P = P * diagonal_torus_element_root_group_frobenius H u) (z : ∀ a σ, respects_quadratic_scaling P σ a k → H.wt a ⬝ᵥ w_measure = 0)
    (b : ∀ w, (∀ (σ : fixed_weight_structure) V, joint_eigenvector H H (P⁻¹ * P.map σ) V → (w ᵥ* V) ⬝ᵥ w_measure = 0) → prod_pow_units u w = 1) :
    prod_pow_units u (H.wt k) = 1 ∧ (∀ g ∈ U H ⊤ {v | ∃ a σ, respects_quadratic_scaling P σ a k ∧ H.wt a = v}, Commute (diagonal_torus_element_root_group_frobenius H u) g) ∧ (∀ x ∈ D.shifted_set T D.y₀, matrix_degree_bounded.transpose_2 θ x = x) ∧
      ∀ r M α, matrix_degree_bounded.structure_equivalence_section_bundle_quotient D r M T α → Commute α θ := by
  have integer_matrix_one : ∀ (σ : fixed_weight_structure) V, joint_eigenvector H H (P⁻¹ * P.map σ) V → ∀ a τ, respects_quadratic_scaling P τ a k → H.wt a ⬝ᵥ V *ᵥ w_measure = 0 := fun σ V w a τ e => by
    obtain ⟨j, c⟩ := (d.sj σ).row a
    rw [← w.dot_product c, z j _ (d.relation_transitivity_transition_matrix_eigenspace (d.relation_symmetry_transition_matrix_eigenspace c ((d.sj σ).char_zero_cancellation c ((d.sj τ).nonzero_weight_reflects_from_H0 e f))) e f)]
  have total_scale : ∀ a, (∃ τ, respects_quadratic_scaling P τ a k) → prod_pow_units u (H.wt a) = 1 := fun a ⟨τ, e⟩ => b _ fun σ V w => by rw [← dotProduct_mulVec, integer_matrix_one σ V w a τ e]
  have sp : ∀ W : Submodule ℂ (vec_2 D.n ℂ), (∀ x ∈ kernel_zero_submodule H, P *ᵥ x ∈ W) → (∀ a, (∃ τ, respects_quadratic_scaling P τ a k) → P *ᵥ prime_bound a ∈ W) → cons_bit T ≤ W := fun W c e =>
    hT ▸ Submodule.span_le.2 (by
      rintro _ ⟨o, u, rfl | rfl | rfl⟩
      exacts [c _ (r.co o).1, e _ ((galois_span _).1 ⟨o, u, .inl rfl⟩), e _ ((galois_span _).1 ⟨o, u, .inr rfl⟩)])
  have fx : ∀ x ∈ kernel_zero_submodule H, le_pow_base_bound θ *ᵥ P *ᵥ x = P *ᵥ x := fun x c => by rw [mulVec_mulVec, a, ← mulVec_mulVec, unit_action_trivial_on_fixed_points c]
  refine ⟨total_scale k ⟨_, d.constraint_set_reflexive_at_fixed_point (σ := .refl ℂ) rfl⟩, fun g => differential_order.induction_on_U (Commute.one_right _) (fun i _ ⟨c, τ, e, v⟩ x _ => ?_) fun _ _ => Commute.mul_right,
    fun x c => real_embed_injective ?_, fun _ _ α ⟨⟨j, hk⟩, _, _, c⟩ => map_q_matrix_injective ?_⟩
  · exact (differential_order.diagonal_conjugates_root_elem u i x).trans (by rw [← v, total_scale c ⟨τ, e⟩, Units.val_one, one_mul])
  · have := sp (LinearMap.eqLocus (le_pow_base_bound θ).mulVecLin LinearMap.id) fx (fun a' e => show le_pow_base_bound θ *ᵥ _ = P *ᵥ _ by
      rw [mulVec_mulVec, a, ← mulVec_mulVec, diagonal_torus_element_root_group_frobenius, differential_order.diagonal_mul_single_eq_smul, total_scale a' e, Units.val_one, one_smul]) (M.maps_into c.2)
    have t := fx _ (d.action_preserves_C (M.maps_into d.tower_one_lower_bound.1.2.2))
    rw [d.int_to_real_add_hom] at t
    rw [show unit_conjugate (x - D.y₀) = unit_conjugate x - unit_conjugate D.y₀ from funext fun i => ofReal_sub _ _] at this
    rw [linear_map_norm_smul, ← sub_left_inj (a := unit_conjugate D.y₀)]
    exact (by rw [mulVec_sub, t] : _ = le_pow_base_bound θ *ᵥ (unit_conjugate x - unit_conjugate D.y₀)).trans this
  · have k : P⁻¹ * (le_pow_base_bound α * P) * diagonal_torus_element_root_group_frobenius H u = diagonal_torus_element_root_group_frobenius H u * (P⁻¹ * (le_pow_base_bound α * P)) := inner_product_identity.2 fun i j e => by
      rw [← sub_add_cancel (H.wt i) (H.wt j), differential_order.prod_pow_units_add, b (H.wt i - H.wt j) fun σ V w => ?_, one_mul]
      obtain ⟨y, co⟩ := weight_condition_existence d.σ (V *ᵥ w_measure)
      have t := sp (LinearMap.ker (B D.L (P *ᵥ y))) (fun x c => show B D.L _ _ = 0 by rw [← d.homogenize_with_none, bilinear_form_vanishes_on_weight_set d.σ co.1 c, mulVec_zero])
        fun a ⟨τ, e⟩ => show B D.L _ _ = 0 by rw [← d.homogenize_with_none, bilinear_on_weight_vector co.1, co.2, integer_matrix_one σ V w a τ e, Int.cast_zero, zero_smul, mulVec_zero]
      have t2 : le_pow_base_bound α *ᵥ P *ᵥ y = P *ᵥ y := M.span_le_iff (𝔱 := LinearMap.eqLocus α.mulVecLin LinearMap.id)
        (W := LinearMap.eqLocus (le_pow_base_bound α).mulVecLin LinearMap.id) (fun t b =>
          funext fun i => ((Rat.castHom ℂ).map_mulVec α t i).symm.trans (congrArg _ (congrFun b i))) (lie_algebra_galois_descent.2 fun φ => c _ fun x v => by
            rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← M.linear_map_scalar_commute, ← LT.ad_rational_lift, ← b_eq_ad_mul_vec, b_antisymmetric, show B D.L _ _ = 0 from t (M.set_Q_membership v), neg_zero]
            exact funext fun _ => neg_eq_zero.2 (map_zero φ))
      have sum_bounded_by_next_growth := bilinear_intertwine_iff_adjoint.1 ((d.homogenize_with_none.action_preserves_membership d.r).mul ((k_implies_diagonal_condition hk).mul d.homogenize_with_none)) y
      rw [← mulVec_mulVec, ← mulVec_mulVec, t2, d.tower_10_pow_100, ad_is_diagonal_on_kernel co.1] at sum_bounded_by_next_growth
      have := inner_product_identity.1 sum_bounded_by_next_growth i j e
      rw [← dotProduct_mulVec, sub_dotProduct, sub_eq_zero]
      exact Int.cast_injective (((co.2 i).symm.trans this.symm).trans (co.2 j))
    have e : le_pow_base_bound θ = P * diagonal_torus_element_root_group_frobenius H u * P⁻¹ := by rw [← a, mul_assoc, d.r, mul_one]
    rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, e]
    linear_combination (norm := noncomm_ring) P * k * P⁻¹ - d.r * le_pow_base_bound α * P * diagonal_torus_element_root_group_frobenius H u * P⁻¹ + P * diagonal_torus_element_root_group_frobenius H u * P⁻¹ * le_pow_base_bound α * d.r

theorem char_p_nonzero_int_mod_p {F : Type} [Field F] (h : p.Prime) (z : (p : F) = 0) {m : ℤ} (a : m ≠ 0) (b : m.natAbs < p) : (m : F) ≠ 0 := fun e => by
  obtain ⟨x, y, t⟩ := (Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_lt_prime (Int.natAbs_ne_zero.2 a) b h) : IsCoprime (p : ℤ) m).map
    (Int.castRingHom F)
  simp [z, e] at t
theorem pair_representation_set {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) : ∃ ν c, ∀ i, v i ≠ 0 → ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 →
    (2 : F) ^ (v i ⬝ᵥ ν) ≠ 1 := by
  obtain ⟨ν, h⟩ := algebraic_group_decomposition.gen (fun i : {i // v i ≠ 0} => v i.1) fun i => i.2
  obtain ⟨c, g⟩ := Finite.exists_le fun i => ((2 : ℤ) ^ (v i ⬝ᵥ ν).natAbs - 1).natAbs
  refine ⟨ν, c, fun i a F _ p b d z e => char_p_nonzero_int_mod_p b z (sub_ne_zero.2 (one_lt_pow₀ one_lt_two (Int.natAbs_ne_zero.2 (h ⟨i, a⟩))).ne') ((g i).trans_lt d) ?_⟩
  rcases (v i ⬝ᵥ ν).natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e
variable (w : loc_global_hypotheses) (e : Loc p)
include w
theorem residue_zero_iff_valuation_lt_one_etale_ring_hom {a : e.W} : residue e.W a = 0 ↔ (p : e.W) ∣ a := by
  rw [residue_eq_zero_iff, ← eq_maximalIdeal (option_degree_weight w e).2.2.1]; exact Ideal.mem_span_singleton
theorem residue_eq_iff_congruent_mod_p {a b : e.W} : residue e.W a = residue e.W b ↔ (p : e.W) ∣ a - b := by rw [← residue_zero_iff_valuation_lt_one_etale_ring_hom w, map_sub, sub_eq_zero]
theorem residue_preserved_under_galois_restriction {a b : e.W} (h : residue e.W a = residue e.W b) : residue e.W (e.sigma_on_W a) = residue e.W (e.sigma_on_W b) :=
  (residue_eq_iff_congruent_mod_p w e).2 (map_sub e.sigma_on_W a b ▸ map_dvd_2 e.sigma_on_W ((residue_eq_iff_congruent_mod_p w e).1 h))
theorem prime_maps_to_zero_residue : (p : ResidueField e.W) = 0 := (map_natCast (residue e.W) p).symm.trans ((residue_zero_iff_valuation_lt_one_etale_ring_hom w e).2 dvd_rfl)
theorem cayley_hamilton_generalized (k : local_field_conditions) (l : 2 < p) (t : e.Wˣ) (η : ℤˣ) (a : e.sigma_on_W t = (t ^ (η : ℤ)).1) (b : residue e.W t ^ 4 ≠ 1) : ∃ d, e.sigma_on_W d = d ∧
    ∀ d' s, e.sigma_on_W d' = d' → residue e.W d' = residue e.W d → s ^ 2 = twist_map e d' → ∃ (z ζ : e.Wˣ) (ε : ℤˣ), twist_map e z = s ∧
      twist_map e ζ = (1 + s) / (1 - s) ∧ residue e.W ζ = residue e.W t ^ (ε : ℤ) ∧ e.sigma_on_W ζ = (ζ ^ (η : ℤ)).1 := by
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using char_p_nonzero_int_mod_p e.v.hp.1 (prime_maps_to_zero_residue w e) two_ne_zero l
  have t0 := (t.isUnit.map (residue e.W)).ne_zero
  have t1 : residue e.W t - 1 ≠ 0 := fun z => b (by rw [sub_eq_zero.1 z, one_pow])
  have t2 : residue e.W t + 1 ≠ 0 := fun z => b (by rw [eq_neg_of_add_eq_zero_left z]; norm_num)
  obtain ⟨c, hc⟩ := (residue_ne_zero_iff_isUnit (t.1 + 1)).1 (by simpa using t2)
  have s1 : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ ((t - 1) * c⁻¹.1) = (φ t - 1) / (φ t + 1) := fun φ => by simp [hc, div_eq_mul_inv]
  have s2 : e.sigma_on_W ((t - 1) * c⁻¹.1) = (η : ℤ) * ((t - 1) * c⁻¹.1) := twist_map_injective e ((s1 ((twist_map e).comp e.sigma_on_W)).trans (by
    have u0 := (t.isUnit.map (twist_map e)).ne_zero
    have u1 : twist_map e t + 1 ≠ 0 := by simpa [hc] using (c.isUnit.map (twist_map e)).ne_zero
    have double_submodule_via_product : 1 + twist_map e t ≠ 0 := add_comm _ (1 : ℂ) ▸ u1
    rw [map_mul, s1, RingHom.comp_apply, a]
    rcases Int.units_eq_one_or η with rfl | rfl <;> simp
    field_simp; ring))
  have cancellation_mod_three := s1 (residue e.W)
  generalize (t - 1) * c⁻¹.1 = s₀ at *
  have eta_sq_le_t2_eta : ((η : ℤ) : e.W) ^ 2 = 1 := by rcases Int.units_eq_one_or η with rfl | rfl <;> simp
  refine ⟨s₀ ^ 2, by rw [map_pow, s2, mul_pow, eta_sq_le_t2_eta, one_mul], fun d' s f g h => ?_⟩
  obtain ⟨z, rfl, o⟩ := (k.2 p e l).2.1 s₀ d' s ((residue_ne_zero_iff_isUnit _).1 (cancellation_mod_three ▸ div_ne_zero t1 t2)) ((residue_eq_iff_congruent_mod_p w e).1 g) h
  obtain ⟨ε, o⟩ : ∃ ε : ℤˣ, residue e.W z = residue e.W ((ε : ℤ) * s₀) := o.elim (fun o => ⟨1, (residue_eq_iff_congruent_mod_p w e).2 (by simpa using o)⟩)
    fun o => ⟨-1, (residue_eq_iff_congruent_mod_p w e).2 (by simpa using o)⟩
  have one_le_two_pow_nat := residue_preserved_under_galois_restriction w e o
  rw [map_mul e.sigma_on_W, s2, map_intCast, mul_left_comm, map_mul, ← o, map_intCast] at one_le_two_pow_nat
  rw [map_mul, cancellation_mod_three, map_intCast] at o
  have n : residue e.W z ≠ 0 ∧ 1 + residue e.W z ≠ 0 ∧ 1 - residue e.W z ≠ 0 ∧
      (1 + residue e.W z) / (1 - residue e.W z) = residue e.W t ^ (ε : ℤ) := by
    have q_bracket_bound : 1 + (residue e.W t - 1) / (residue e.W t + 1) = 2 * residue e.W t / (residue e.W t + 1) := by field_simp; ring
    have pm_identity : 1 - (residue e.W t - 1) / (residue e.W t + 1) = 2 / (residue e.W t + 1) := by field_simp; ring
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [o, q_bracket_bound, pm_identity, ← sub_eq_add_neg, two, t0, t1, t2] <;> field_simp
  obtain ⟨z, rfl⟩ := (residue_ne_zero_iff_isUnit z).1 n.1
  obtain ⟨x, hx⟩ := (residue_ne_zero_iff_isUnit (1 + z.1)).1 (by simpa using n.2.1)
  obtain ⟨y, hy⟩ := (residue_ne_zero_iff_isUnit (1 - z.1)).1 (by simpa using n.2.2.1)
  have existence_bound_nat_param : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ (x * y⁻¹).1 = (1 + φ z) / (1 - φ z) := fun φ => by simp [hx, hy, div_eq_mul_inv]
  have iterated_ack_right_bound : e.sigma_on_W z = (η : ℤ) * z := (sq_eq_sq_iff_eq_or_eq_neg.1 (by
    rw [mul_pow, eta_sq_le_t2_eta, one_mul, ← map_pow, twist_map_injective e ((map_pow _ _ _).trans h), f])).resolve_right fun q => by
      rw [q, map_neg, map_mul, map_intCast, neg_eq_iff_add_eq_zero, ← two_mul] at one_le_two_pow_nat
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp [two, n.1] at one_le_two_pow_nat
  refine ⟨z, x * y⁻¹, ε, rfl, existence_bound_nat_param _, (existence_bound_nat_param _).trans n.2.2.2, twist_map_injective e ((existence_bound_nat_param ((twist_map e).comp e.sigma_on_W)).trans ?_)⟩
  rw [RingHom.comp_apply, iterated_ack_right_bound]
  rcases Int.units_eq_one_or η with rfl | rfl
  · simpa using (existence_bound_nat_param (twist_map e)).symm
  · simp [hx, hy, div_eq_mul_inv, sub_eq_add_neg]

end almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
