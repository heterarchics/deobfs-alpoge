import Proofs.lie_algebra_det_bounds
import Proofs.matrix_border_kronecker

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.E
open Pointwise
theorem bounded_coefficient_existence_for_prime (n l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ (n * n), fast_growing_bounds_algebraic.gl_scaling_invariance.apply_E_to_n_l n l c := ⟨l ^ (n * n), le_rfl, fun G _ ϱ ξ G₂ s hN ⟨g₀, h₀, n₀⟩ => by
  obtain ⟨A, eA⟩ : ∃ A, A = Submodule.span ℤ_[l] (ϱ '' G₂) := ⟨_, rfl⟩
  have bound_q_P : ∀ g ∈ G₂, ϱ g ∈ A := fun g h => eA ▸ Submodule.subset_span ⟨g, h, rfl⟩
  have ind : ∀ (W : Type) [AddCommGroup W] [Module ℤ_[l] W] (f : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] W)
      (B : Submodule ℤ_[l] W), (∀ g ∈ G₂, f (ϱ g) ∈ B) → ∀ a ∈ A, f a ∈ B := fun W _ _ f B h a ha =>
    (Submodule.span_le (p := B.comap f)).2 (by rintro _ ⟨g, b, rfl⟩; exact h g b) (eA ▸ ha)
  have A_j_le_F : ∀ g ∈ G₂, ∀ a ∈ A, ϱ g * a ∈ A := fun g h => ind _ (LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by
    simpa using bound_q_P _ (G₂.mul_mem h h')
  have combined_param : ∀ g, ∀ a ∈ A, ϱ g * a * ϱ g⁻¹ ∈ A := fun g =>
    ind _ (LinearMap.mulRight _ (ϱ g⁻¹) ∘ₗ LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by simpa using bound_q_P _ (hN.conj_mem _ h' g)
  have q : ∀ g ∈ G₂, ∀ g', ∀ a ∈ A, ϱ g' = ϱ g + (l : ℤ_[l]) • a → ∃ a ∈ A, ϱ (g⁻¹ * g') = 1 + (l : ℤ_[l]) • a :=
    fun g h g' a ha e => ⟨_, A_j_le_F _ (G₂.inv_mem h) a ha, by rw [map_mul, e, mul_add, ← map_mul, inv_mul_cancel, map_one,
      Matrix.mul_smul]⟩
  let N : Subgroup G :=
    { carrier := {g | g ∈ G₂ ∧ ∃ a ∈ A, ϱ g = 1 + (l : ℤ_[l]) • a}
      mul_mem' := fun {g g'} ⟨h, a, ha, e⟩ ⟨h', a', ha', e'⟩ => ⟨G₂.mul_mem h h', a + ϱ g * a', add_mem ha (A_j_le_F g h a' ha'), by
        rw [map_mul, e', mul_add, mul_one, Matrix.mul_smul, smul_add, ← add_assoc, ← e]⟩
      one_mem' := ⟨G₂.one_mem, 0, zero_mem _, by simp⟩
      inv_mem' := fun {g} ⟨h, a, ha, e⟩ => ⟨G₂.inv_mem h, by simpa using q g h 1 (-a) (neg_mem ha) (by simp [e])⟩ }
  obtain ⟨_, ⟨g₁, h₁, rfl⟩, basis_product⟩ := wellFounded_dvdNotUnit.has_min ((fun g => ξ (ϱ (s * g))) '' G₂) ⟨_, g₀, h₀, rfl⟩
  have dvd_map : ∀ g ∈ G₂, ξ (ϱ (s * g₁)) ∣ ξ (ϱ (s * g)) := fun g h => by_contra fun c => basis_product _ ⟨g, h, rfl⟩
    (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left c) c)
  obtain ⟨k, hk⟩ := (Ideal.span {(l : ℤ_[l])}).exists_pow_inf_eq_pow_smul A
  have : Module.Finite ℤ_[l] A := Module.Finite.iff_fg.2 (IsNoetherian.noetherian A)
  let b := Module.finBasis ℤ_[l] A
  have inj : Function.Injective fun (x : G₂ ⧸ N.subgroupOf G₂) i => PadicInt.toZMod (b.repr ⟨_, bound_q_P _ x.out.2⟩ i) :=
    fun x y e => by
      have : ∀ i, (l : ℤ_[l]) ∣ b.repr (⟨_, bound_q_P _ y.out.2⟩ - ⟨_, bound_q_P _ x.out.2⟩) i := fun i => by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
          map_sub, Finsupp.sub_apply, map_sub, sub_eq_zero]
        exact (congrFun e i).symm
      choose t ht using this
      have e2 : (⟨_, bound_q_P _ y.out.2⟩ - ⟨_, bound_q_P _ x.out.2⟩ : A) = (l : ℤ_[l]) • b.equivFun.symm t :=
        b.equivFun.injective (funext fun i => by rw [map_smul, LinearEquiv.apply_symm_apply]; exact ht i)
      rw [← x.out_eq, ← y.out_eq]
      exact QuotientGroup.eq.2 ⟨(x.out⁻¹ * y.out).2, q _ x.out.2 _ _ (b.equivFun.symm t).2
        (eq_add_of_sub_eq' (congrArg Subtype.val e2))⟩
  have fin := Finite.of_injective _ inj
  refine ⟨g₁, h₁, N, k + 1, ⟨fun g ⟨h, a, ha, e⟩ g' => ⟨hN.conj_mem g h g', _, combined_param g' a ha, ?_⟩⟩, fun _ h => h.1,
    Nat.card_pos.ne', (Nat.card_le_card_of_injective _ inj).trans ?_, fun g h d => ⟨h, ?_⟩, fun g ⟨_, a, ha, e⟩ => ?_⟩
  · rw [map_mul, map_mul, e, mul_add, add_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_smul, Matrix.smul_mul]
  · rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (A.finrank_le.trans (by simp [Module.finrank_matrix]))
  · choose y hy using d
    have m := (hk (k + 1) k.le_succ).le ⟨show ϱ g - 1 ∈ _ from (show ϱ g - 1 = (l : ℤ_[l]) ^ (k + 1) • Matrix.of y from
      Matrix.ext hy) ▸ Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial,
      sub_mem (bound_q_P g h) (map_one ϱ ▸ bound_q_P 1 G₂.one_mem)⟩
    rw [Nat.add_sub_cancel_left, pow_one, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at m
    obtain ⟨a, ha, e⟩ := m
    exact ⟨a, ha.2, eq_add_of_sub_eq' e.symm⟩
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (ind _ (ξ ∘ₗ LinearMap.mulLeft _ (ϱ s)) (Ideal.span {ξ (ϱ (s * g₁))})
      (fun g h => Ideal.mem_span_singleton.2 (by simpa using dvd_map g h)) _ (A_j_le_F g₁ h₁ a ha))
    replace ht : ξ (ϱ (s * g₁) * a) = ξ (ϱ (s * g₁)) * t := by rw [← ht, ϱ.map_mul, mul_assoc]; rfl
    rw [ϱ.map_mul (s * g₁), e, mul_add, mul_one, Matrix.mul_smul, map_add, map_smul, ht, smul_eq_mul, mul_left_comm, ← mul_one_add]
    refine mul_ne_zero (ne_zero_of_dvd_ne_zero n₀ (dvd_map g₀ h₀)) fun z => (PadicInt.prime_p (p := l)).not_dvd_one ⟨-t, ?_⟩
    linear_combination z⟩
end almost_complex_lattice_automorphic.E
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix NumberField Module
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure matrix_reduction_relation)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map transfer_relation_at_N arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds analytic_path_structure weight_space_structure)
theorem bounded_coefficient_existence_general_finite_type (hN : gaussian_lipschitz_bound) (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) :
    ∃ c ≤ l ^ ((Fintype.card κ + 1) ^ (s * d) * (Fintype.card κ + 1) ^ (s * d)), fast_growing_bounds_algebraic.gl_scaling_invariance.bounded_index_subgroup_parametric_witness_extraction κ l d s c := by
  have h_meet_step : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m → g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m} :=
    fun n l _ i g hg hu m hm => (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm
  obtain ⟨c, hb, hc⟩ := E.bounded_coefficient_existence_for_prime (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, by simpa using hb, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have h_one_le_nu : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have h_nonneg_5 : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have h_nu_bound_3 : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h_one_le_nu
  have h_p_divides : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans h_nu_bound_3) (identity_matrix_entry_norm_le_one a b))
  let g_matrix_def : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, h_p_divides g a b⟩ : ℤ_[l])
  have h_z_nonneg : ∀ g, (g_matrix_def g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let rep_2 : G →* Matrix κ κ ℤ_[l] :=
    { toFun := g_matrix_def
      map_one' := hinj (by
        show (g_matrix_def 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [h_z_nonneg, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (g_matrix_def (g * h)).map _ = (g_matrix_def g * g_matrix_def h).map _
        rw [h_z_nonneg, map_mul, Matrix.map_mul, h_z_nonneg, h_z_nonneg]) }
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ g, (rep_2 g).map PadicInt.Coe.ringHom = ϱ g := h_z_nonneg
  let bound_3 : G →* _ := (option_extend_ring_hom κ (s * d) ℤ_[l]).comp rep_2
  let h_radius_2 : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp bound_3
  have h_ratio_2 : ∀ g, (bound_3 g).map PadicInt.Coe.ringHom = option_extend_ring_hom κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (option_extend_ring_hom κ (s * d) ℤ_[l] (rep_2 g)).map _ = _
    rw [determinant_map_ring_hom, one_point_weighted_sum_probabilistic_independence_bounds]
  have h_teichmuller_mem : ∀ g, h_radius_2 g = (option_extend_ring_hom κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (bound_3 g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← h_ratio_2, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → h_radius_2 g ∈ Algebra.adjoin ℂ {h_radius_2 g ^ m} := by
    intro g m hm
    rw [h_teichmuller_mem]
    refine h_meet_step _ l i _ (det_near_identity_bound _ (by positivity) h_nu_bound_3 (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((option_extend_ring_hom κ (s * d) ℚ_[l]).comp ϱ)
  have h_q_exists_6 : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = bilinear_pairing W (h_radius_2 g) := by
    intro P hP
    obtain ⟨w, hw⟩ := poly_degree_mv_eval (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [h_teichmuller_mem, determinant_map_ring_hom]
    refine h1.trans ?_
    simp only [bilinear_pairing]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [option_extend_ring_hom]
  have total_coeff_degree : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have derivative_support_uniqueness : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, h_w_le_truncation⟩ := h_q_exists_6 _ (total_coeff_degree S)
      have hFg : bilinear_pairing WF (h_radius_2 g) ≠ 0 := by
        rw [← h_w_le_truncation, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, h_scaled_bound_9, -, -, n_le_iterate⟩ := padic_congruence_subgroup_transfer hc bound_3 i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have h_norm_bound_23 : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at h_scaled_bound_9
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨centralizer_adjoin_approximation, subgroup_le⟩ := h_q_exists_6 (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, bilinear_pairing centralizer_adjoin_approximation (h_radius_2 (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := vanishing_on_normal_subgroup_extends h_radius_2 hadj centralizer_adjoin_approximation N h_norm_bound_23 (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← subgroup_le] at this
        exact hg' this
      obtain ⟨h, hh, kernel_nonzero⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | mem_filter_2
      · rwa [subgroup_le]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [h_w_le_truncation]
          exact n_le_iterate h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' mem_filter_2
  obtain ⟨log2_color_count, hgs⟩ := derivative_support_uniqueness Finset.univ
  obtain ⟨WF, h_w_le_truncation⟩ := h_q_exists_6 _ (total_coeff_degree Finset.univ)
  haveI := hG₂
  have h_d0_property : ∃ h₀ ∈ G₂, bilinear_pairing WF (h_radius_2 (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := vanishing_on_normal_subgroup_extends h_radius_2 hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * log2_color_count)
    rw [mul_inv_cancel_left, ← h_w_le_truncation, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := padic_congruence_subgroup_transfer hc bound_3 i WF G₂ g₀ hG₂ h_d0_property
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg h_j_bound_2
    apply h5 g hg
    intro P Q'
    have box_extension_bound := det_near_identity_bound (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) h_one_le_nu)
      (ϱ g) (fun a b => (h_j_bound_2 a b).le) P Q'
    have hcoe : (((bound_3 g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (option_extend_ring_hom κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← h_ratio_2]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((bound_3 g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact box_extension_bound
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [h_w_le_truncation]
      exact reduction_coordinate_height_dichotomy g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)
end almost_complex_lattice_automorphic.valuation_integrality_spectral
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.B
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open MvPolynomial (eval)
theorem natural_number_property_implication {c : ℕ} (h : fast_growing_bounds_algebraic.gl_scaling_invariance.commutative_derivation_identity_witness_extraction c) (galois_discriminant_cond : galois_discriminant_condition) : ∀ (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] (A : Subgroup (bounded_chart_structure k)) (τ : bounded_chart_structure k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → growth_bound_structure A → ramification_controlled_set r (bounded_chart_structure k) → compatible_lift_data r A → ∃ (p : ℕ) (v : rule_entry p), ∃ g ∈ A, diophantine_valuation_approximation.has_relatively_compact_range v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := fun k _ A τ r n height_zero_real ⟨k', _, o⟩ u u' => by
  have := product_sum_eval k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (bounded_chart_structure k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, decomposition_group_antitone le_sup_left m⟩, o _ (decomposition_group_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) height_zero_real
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (galois_discriminant_cond k).1] using f⟩
theorem prime_base_case_bound (ne : fast_growing_bounds_algebraic.gl_scaling_invariance.bounded_B_for_all_eps) (twisted_coeval_term : gaussian_lipschitz_bound) (log : p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ ((D.n + 1) ^ (D.n * (2 * D.n ^ 2)) * (D.n + 1) ^ (D.n * (2 * D.n ^ 2))),
    ∀ {C : D.galois_descent_data_approximation_admissibility} {k y} (R : galois_representation_structure_valuation_integrality_spectral C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (bounded_chart_structure k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, unit_coefficient_in_valuation_ring D ε → ∀ τ ∈ K R (l ^ 2), approx_norm i ε (R.ϱ l τ) ≤ approx_norm i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (centralizer_idempotent_decomp D).2
  choose Q q_bracket_bound pm_identity ev_negation_identity using fun ε g => ne D.n ε g
  obtain ⟨c, hc, h⟩ := bounded_coefficient_existence_general_finite_type twisted_coeval_term (Fin D.n) l (2 * D.n ^ 2) s.card
  refine ⟨c, hc.trans (by
    rw [Fintype.card_fin]; have := (Fact.out : l.Prime).pos; have := fast_growing_bounds_algebraic.gl_scaling_invariance.epsilon_set_card_bound a; gcongr <;> omega), fun {C k y} R i G G₂ g₀ m p p' nm fintype_index => ?_⟩
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), approx_norm i ε (R.ϱ l τ) ≤ approx_norm i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := exists_max_on_nonempty_set (S := K R (l ^ 2)) (fun τ => approx_norm i ε (R.ϱ l τ)) (fun _ => matrix_spectrum_cardinality_bound _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fintype_index τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (rho_power_invariance i twisted_coeval_term log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨fintype_index⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, ackermann_bound_by_A, e0, iterate_ack_four_le_ack_six, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => K_R_prime_power_approximation (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨q_bracket_bound _ _, g (s.equivFin.symm j), pm_identity _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, iterate_ack_four_le_ack_six _ b.1 fun u v => (K_R_prime_power_approximation b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ ackermann_bound_by_A
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (ev_negation_identity ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end almost_complex_lattice_automorphic.valuation_integrality_spectral.B
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.B
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {S : zeta_measure_structure}
theorem property_transfer {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {D : data_bundle_almost_complex_lattice_automorphic} (x : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∃ n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.apply_S_D_to_D S D c n) : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ {y k η} (R : galois_representation_structure_valuation_integrality_spectral (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).monotone_predicate_le k y →
    (S.C D).bounded_growth_embeddings k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, compatible_lift_data r (K R (N ^ j)) := by
  obtain ⟨c, _, n, _, h⟩ := x
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun {y k η} R N X a b triangular_action_conditions p q => ?_⟩
  obtain ⟨r, height_zero_real, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_matrix_zmod n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos height_zero_real o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (K_R_membership_criterion (pow_pos triangular_action_conditions j) m).2 (h _ q O σ γ (pow_pos triangular_action_conditions j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, triangular_action_conditions.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (fixing_subgroup_membership.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine big_O_add (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (big_O_pow q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd triangular_action_conditions N.prod_primeFactors_dvd) _)
theorem existence_bound_A32 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {a a' n n' b b' c : ℕ} (_ : a ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : a' ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : n ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : n' ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (_ : b ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : b' ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ e ≤ fast_growing_bounds_algebraic.A 29 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => big_O_pow (big_O_add x (big_O_add x (big_O_mul x (I.trans (big_O_mul x (nat_cast_le_X_pow x a') (big_O_mul x (nat_cast_le_X_pow x a)
    (big_O_mul x (big_O_pow N n) (big_O_pow N n'))))) d) (big_O_add x s (big_O_add x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem combined_polynomial_bound_for_two_data_sets {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (is_evaluation_lift_propagation : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.commutative_derivation_identity_witness_extraction c) (galois_discriminant_cond : galois_discriminant_condition) (ne : fast_growing_bounds_algebraic.gl_scaling_invariance.bounded_B_for_all_eps) (twisted_coeval_term : gaussian_lipschitz_bound) (log : p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) {D D' : data_bundle_almost_complex_lattice_automorphic}
    (hn : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (hn' : D'.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (s : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∃ n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.apply_S_D_to_D S D c n) (s' : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∃ n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.apply_S_D_to_D S D' c n) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 29 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.uniform_bounded_prime_from_conjunction S D D' c := by
  obtain ⟨a, ha, st⟩ := prime_base_case_bound ne twisted_coeval_term log centralizer_idempotent_decomp D 3
  obtain ⟨a', ha', st'⟩ := prime_base_case_bound ne twisted_coeval_term log centralizer_idempotent_decomp D' 3
  obtain ⟨b, hb, multiplicative_theta_operator_algebra⟩ := property_transfer f_preserves_bound s
  obtain ⟨b', hb', field_transfer_result⟩ := property_transfer f_preserves_bound s'
  obtain ⟨c, hc, pl⟩ := is_evaluation_lift_propagation
  replace pl := natural_number_property_implication pl galois_discriminant_cond
  obtain ⟨e, he, h⟩ := existence_bound_A32 f_preserves_bound (n := D.n ^ 2) (n' := D'.n ^ 2) (ha.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)) (ha'.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound) hb hb' hc
  refine ⟨e, he, fun y y' k η R R' i N r g₀ h1 h2 h3 h4 triangular_action_conditions height_zero_real u m m' => ?_⟩
  have := h1.2.1
  have eta_pos := h2.1
  have p_adic_prime_nonzero := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast triangular_action_conditions
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have n0_times_c0_cubed_bound : 3 ≤ X := by linarith
  have square_cubic_bound : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact big_O_mul (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := multiplicative_theta_operator_algebra R _ X h1 h2 M0 (by linarith) square_cubic_bound
  obtain ⟨t', sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties⟩ := field_transfer_result R' _ X h3 h4 M0 (by linarith) square_cubic_bound
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (lower_monotone_in_level (dvd_mul_right _ _)) (lower_monotone_in_level (dvd_mul_right _ _))
  have op := fun j => (K_R_satisfies_property R (pow_pos M0 j)).good_map_inter (K_R_satisfies_property R' (pow_pos M0 j))
  have indicator_vec : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (K_R_index_bound R M0).1 (K_R_index_bound R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (lower_monotone_in_level (dvd_pow_self _ (by omega))) (lower_monotone_in_level (dvd_pow_self _ (by omega)))) (inf_le_left.trans (lower_monotone_in_level (indicator_vec _ _ (by omega))))) ackermann_bound_by_A
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, bound_iterated, B, k_leq_R_bound, j', card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).property_R_monotone_with_params galois_discriminant_cond)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (lower_monotone_in_level (indicator_vec j' _ (by omega))))).trans le_two_pow_T
  obtain ⟨p, v, g, c1, c2, abs_le_one_cases, main_result_step_three, linear_bound_coefficient⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (card_le_two_pow_T _ (mul_mem m1 (le (a2 bound_iterated)))) (by positivity)
    ((op _).mono s2) (congruence_subgroup_div_mono u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      implies_four_properties _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have double_poly_map := mul_mem bound_iterated (k_leq_R_bound c1)
  have ad_J_is_idempotent_cubed := mul_mem m1 (le (a2 double_poly_map))
  have galois_division_valuation : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 double_poly_map)
  rw [← mul_assoc] at ad_J_is_idempotent_cubed
  refine ⟨p, v, _, c2, main_result_step_three, mt (·.mul_right _) abs_le_one_cases, ⟨ad_J_is_idempotent_cubed.1, mul_assoc _ g₂ g ▸ iterate_ack_four_le_ack_six _ double_poly_map⟩, ⟨ad_J_is_idempotent_cubed.2, poly_struct_invariance g c1⟩,
    congruence_iff_in_kernel.2 (lower_monotone_in_level (dvd_mul_left _ _) galois_division_valuation.1), congruence_iff_in_kernel.2 (lower_monotone_in_level (dvd_mul_left _ _) galois_division_valuation.2), linear_bound_coefficient.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) square_cubic_bound (by linarith) t1 opaque_implication_3 ?_
  exact_mod_cast block_matrix_assembly.trans (Nat.mul_le_mul_left _ (a_le_t_minus_invR_times_J_with_Q.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (K_R_index_bound R M0).2 (K_R_index_bound R' M0).2)))))
end almost_complex_lattice_automorphic.valuation_integrality_spectral.B
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.B
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open Filter Topology
variable {S : zeta_measure_structure}
theorem existence_of_bounded_conjugation_property_for_topological_data {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (field_descent_valuation_3 : F.field_descent_valuation) (max_bound_bounded_arithmetic_instances_3_2 : spectrum_cardinality_limit_preservation_lie_adjugation_intertwining) (twisted_coeval_term : gaussian_lipschitz_bound) (log : p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) (existence_of_l_adic_element_result : existence_of_l_adic_element) (bounded_search_existence : refinement_existence) (lifting_with_ring_hom : separable_element_valuation_bound_valuation_integrality_spectral)
    (inv_fun_decode_roundtrip : Ext S → height_comparison_inequality_valuation_integrality_spectral S) (x : Ext S) (rk : p_adic_membership_claim S) {D U₀} (s : Top.good_subspace_with_prime_rank D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (tower_one_lower_bound : ∀ y ∈ D.X, y ∈ real_span_lie U₀ → uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y) {c c' ζ} (_ : c' ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (span_of_algebra_map_image : fast_growing_bounds_algebraic.gl_scaling_invariance.algebraic_zeta_property S D r₀ c c' ζ) (h_mu_property : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.loc_main_torsion_witness_extraction S D c)
    (id : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.bounded_denominator_implies_witness D c) : ∃ c ≤ fast_growing_bounds_algebraic.A 12 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.good_subspace_norm_power_decay S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, span_of_algebra_map_image⟩ := span_of_algebra_map_image
  obtain ⟨c₁, _, h_mu_property⟩ := h_mu_property
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, height_zero_real, r1, h_mu_property⟩ := h_mu_property y k η hi hh
  have c0_prime_bound : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i k_leq_R_bound block_matrix_assembly card_le_two_pow_T m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (big_O_add c0_prime_bound r1 ((Real.log_le_self (by positivity)).trans (nat_cast_le_X_pow c0_prime_bound _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have two_pow_le_ack_three := factorial_divisibility_implies_bound w card_le_two_pow_T (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, span_of_algebra_map_image, -, ce, -⟩ := span_of_algebra_map_image p w y γ k_leq_R_bound (tower_one_lower_bound y hi.1 hy) ((K_R_membership_criterion (R := R) (by omega) mk).1 m) (by omega)
    (block_matrix_assembly ▸ fixing_subgroup_membership.1 σ.2 _ hz) (h_mu_property p w (mt (·.mul_right _) card_le_two_pow_T) (block_matrix_assembly ▸ fixing_subgroup_membership.1 σ.2)) (block_matrix_assembly ▸ mk)
  obtain ⟨θ, e1, e2, g_inverse_lipschitz, ⟨N, n1, j, shift_two⟩, N', degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := ce x.ar.1
  obtain ⟨f_i_nonzero, -, d1, d2, ⟨_, -, d3⟩, -⟩ := span_of_algebra_map_image.frob
  have frobenius_lift_degree_bound_result : map_to_real_x δ *ᵥ z = z := real_span_le_iff (W := (map_to_real_x δ).mulVecLin.eqLocus .id).2 (fun a h => (coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (d2 a h))) span_of_algebra_map_image.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z span_of_algebra_map_image.tor.1.1 θ N N' (p ^ j) g_inverse_lipschitz.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (adjoin_map_mem_subalgebra (Rat.castHom ℝ) e1) ((ad_intertwining_map (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) frobenius_lift_degree_bound_result)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((centralizer_idempotent_decomp D).1 𝔱 δ (Submodule.ext fun b =>
      mem_iff_ad_zero.trans (span_of_algebra_map_image.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) shift_two square_cubic_bound triple_product_cubic_bound
  have t := existence_of_l_adic_element_result D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk span_of_algebra_map_image
  obtain ⟨W', -, W_Ex_zero_if_EE_eigen, h_val_eq_max, extended_weight_root_height_bounds_3, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o theta_log_map => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast big_O_pow (big_O_add p2 (big_O_add p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast degree_triple))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, -⟩ := t l o
  have u := w_of_EE_identity.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {map_ofReal_formula θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, log_cubed_bound, rfl⟩ := factorization_under_powered_representation log theta_log_map (mul_pos c0 f_i_nonzero)
    rw [← map_ad_map, ad_smul_linear_bilinear_symplectic_bounds]
    refine semiconjby_adjoin_extension ?_ _ (adjoin_map_mem_subalgebra v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l _)).2 a log_cubed_bound).1 q))
    rintro _ rfl
    refine ⟨map_ofReal_formula δ ^ f, pow_mem (adjoin_map_mem_subalgebra (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← rational_matrix_embedding_compatibility v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map W_cubed_zero v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => lifting_with_ring_hom D U y _ (bounded_search_existence D U y ex.1).1 (generalized_eigenspace_commutation.2 (Submodule.span_mono (Set.image_mono (lip_value_monotonicity field_descent_valuation_3 ex.1 ex.2.1))
    (generalized_eigenspace_commutation.1 (mem_ad_stabilizer_iff.2 (adjoin_element_preserves_invariant_subspace (valuation_comap_le (abs_bound R mk) (x.span_of_algebra_map_image.2.2.2.2.1 D σ y γ _ mk (projection_satisfies_relation hi.1)) v.κ) (map_ad_map v.κ a ▸ adjoin_map_mem_subalgebra v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l σ)).2 a theta_log_map).1)))))) (minpoly_separable_under_semiconjugacy (sep.map (f := Rat.castHom ℂ)) ((aeval_map_ring_homomorphism (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (spectrum_bound_for_perturbed_ad max_bound_bounded_arithmetic_instances_3_2 log centralizer_idempotent_decomp v e (fun τ => inv_fun_decode_roundtrip x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) theta_log_map b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconjby_adjoin_extension (W := W.map v.κ) (𝒜 := integrality_transfer_through_injective_map D (map_ofReal_formula θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (commute_w_map v.κ w_of_WEx_identity ω h).symm⟩]) π m
    have := (lifting_condition_integrality_embedding_bounded.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (w_of_EE_identity.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (w_of_EE_identity.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w_of_EE_identity.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (K_R_index_bound R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 f_i_nonzero) o
  rw [← pow_mul] at h
  rw [← rho_power_invariance i twisted_coeval_term log (show σ ∈ K R (3 ^ 2) from top.1) e o', rho_power_evaluation_formula i centralizer_idempotent_decomp W_Ex_zero_if_EE_eigen h_val_eq_max extended_weight_root_height_bounds_3 e, ← rho_power_evaluation_formula v.κ centralizer_idempotent_decomp w_of_EE_identity w_of_WEx_identity W_cubed_zero e]
  obtain ⟨a', q, q0, log_cubed_bound, e'⟩ := factorization_under_powered_representation log theta_log_map o'
  refine spectrum_bound_via_adjoint D.mem (map_ad_map v.κ a ▸ adjoin_map_mem_subalgebra v.κ (Algebra.adjoin_le ?_ (rho_l_sigma_in_adjoin log h log_cubed_bound))) (ad_intertwining_map _ (preserves_mem R l _).1.2)
    ((preserves_mem R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', ad_smul_linear_bilinear_symplectic_bounds]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end almost_complex_lattice_automorphic.valuation_integrality_spectral.B
