import Proofs.lie_adjoint_eigenspace
import Proofs.ultrafilter_summable_growth
import Proofs.height_growth_bounded
import Proofs.rational_span_characterization
import Proofs.exponential_decay_covering
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
open Matrix Filter Topology almost_complex_lattice_automorphic.L NormedSpace
variable {n : ℕ} {L : structure_alt_jac n} {x h v X : Fin n → ℝ} {a : ℝ}
def Q_to_B (i : Fin 5) : ℚ := (i.val - 2) / 2
theorem half_integer_grid_injective : Function.Injective Q_to_B := fun i j e => Fin.ext (Nat.cast_injective (R := ℚ) (by
  unfold Q_to_B at e
  linarith))
theorem principal_element_conditions.negated_fin_embedding (t : principal_element_conditions L x h) (boolean_component_weight : v ∈ p_adic_condition L h a) (h0 : v ≠ 0) : ∃ i, a = Q_to_B i := by
  unfold Q_to_B
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases t.up (eigenspace_neg_eigenvalue t.mem t.p boolean_component_weight) (neg_pos.2 ha) with e | e | e
    · exact absurd (by rw [← involution_squared_is_identity t.mem v, e, mulVec_zero]) h0
    · exact ⟨⟨0, by omega⟩, by push_cast; linarith⟩
    · exact ⟨⟨1, by omega⟩, by push_cast; linarith⟩
  · exact ⟨⟨2, by omega⟩, by norm_num⟩
  · rcases t.up boolean_component_weight ha with e | rfl | rfl
    exacts [absurd e h0, ⟨⟨4, by omega⟩, by norm_num⟩, ⟨⟨3, by omega⟩, by norm_num⟩]
theorem principal_element_conditions.matrix_conjugate (t : principal_element_conditions L x h) (hX : X ∈ twist_unit L h) (e : ∀ u ∈ p_adic_condition L h 1, ad L ℝ X *ᵥ u = u) :
    ∃ g g', parabolic_automorphism_structure L g ∧ g * g' = 1 ∧ X = g *ᵥ h := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists t.mem.2 (adjoint_anti_commute t.mem t.p)
  have h0 : h ∈ twist_unit L h := by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.threshold_count
    exact Submodule.subset_span ⟨p, hp, _, e1.trans (mulVec_smul _ _ _).symm⟩
  have h1 : twist_unit L h ≤ (p_adic_condition L h 0 ⊓ (twist_unit L h).comap (left_mult_conjugation L x).mulVecLin) ⊔ (p_adic_condition L h 1 ⊔ p_adic_condition L h 2⁻¹) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, rfl⟩
    rw [SetLike.mem_coe, ← c.spectral_decomposition_identity z, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h2 := mem_wt_iff_eigenvalue.2 (c.spectral_idempotent_eigenvector s z)
    have h3 := eigenspace_neg_eigenvalue t.mem t.p h2
    rcases lt_trichotomy s (-1) with hs | rfl | hs
    · rw [← involution_squared_is_identity t.mem (c.E s *ᵥ z), t.tower_one_lower_bound h3 (by linarith), mulVec_zero, mulVec_zero]
      exact zero_mem _
    · refine Submodule.mem_sup_left ⟨add_neg_cancel (1 : ℝ) ▸ ad_eigenspace_add hu h2, ?_⟩
      show left_mult_conjugation L x *ᵥ _ ∈ twist_unit L h
      rw [neg_neg] at h3
      rw [(left_mult_matrix_is_invertible t.mem.1).commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie]
      exact neg_mem (Submodule.subset_span ⟨_, h3, _, rfl⟩)
    · exact Submodule.mem_sup_right (t.eigenspace_decomposition_ad_eigenspace_trichotomy (ad_eigenspace_add hu h2) (by linarith)))
  obtain ⟨d, ⟨d0, d1⟩, _, hw, e0⟩ := Submodule.mem_sup.1 (h1 (sub_mem h0 hX))
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  have h2 : ∀ w ∈ twist_unit L h, w ⬝ᵥ transpose_relation L ℝ *ᵥ (h - X) = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, z, rfl⟩ := hw
      rw [ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie u, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mem_wt_iff_eigenvalue.1 hu, e u hu]
      simp
    | zero => exact zero_dotProduct _
    | add _ _ _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [smul_dotProduct, h1, smul_zero]
  have h3 : d = 0 := isometry_null_implies_zero t.mem (by
    have h4 := h2 (left_mult_conjugation L x *ᵥ d) d1
    have h5 := eigenspace_neg_eigenvalue t.mem t.p (a := 0) d0
    rwa [← e0, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, ad_eigenspace_orthogonality h5 hb (by norm_num),
      ad_eigenspace_orthogonality h5 ha (by norm_num), add_zero, add_zero, dot_product_symmetry] at h4)
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_smul, mem_wt_iff_eigenvalue.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.tower_one_lower_bound (ad_eigenspace_add hb ha) (by norm_num), ad_antisymmetric_simultaneous_diagonalization_lie, mem_wt_iff_eigenvalue.1 hb]; module
  refine ⟨_, exp (-ad L ℝ ((2 : ℝ) • a)) * exp (-ad L ℝ b), (exp_conjugation_formula b).mul (exp_conjugation_formula ((2 : ℝ) • a)), by
    rw [mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), exp_delta_mul_exp_neg_delta, one_mul, exp_delta_mul_exp_neg_delta], ?_⟩
  rw [← mulVec_mulVec, exp_le_two_pow (v := h) (by rw [e1, mulVec_neg, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ad_self_zero]; simp), e1,
    exp_le_two_pow (by rw [e2, mulVec_neg, ad_self_zero, neg_zero]), e2]
  linear_combination (norm := module) e0 - h3

theorem diag_weight_shift {D : data_bundle_almost_complex_lattice_automorphic} {b : D.cone_data_approximation_admissibility} {x h : vec_2 D.n ℝ} (hP : special_direction_structure b x h) (a : D.cone_data_approximation_admissibility)
    (ha : ∀ j, ad D.L ℝ h *ᵥ int_to_rat_coe (cast_vec_int_to_rat (a.N j)) = int_to_rat_coe (cast_vec_int_to_rat (a.N j))) : H.growth_data_exponential_sum_lattice_energy a := by
  have hx : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : principal_element_conditions D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, left_mult_anticommutes_ad_left hx.1, neg_mulVec], hP.three_way_shifted_sum, hP.scale_factor⟩
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : ∀ u, ad D.L ℝ h *ᵥ u = u → ad D.L ℝ (int_to_rat_coe (φ ∘ h)) *ᵥ u = u ∧ ∀ z, int_to_rat_coe (φ ∘ (ad D.L ℝ u *ᵥ z)) ∈ twist_unit D.L h :=
    fun u hu => by
      induction (hP.top u).1 hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        refine ⟨?_, fun z => Submodule.subset_span ⟨_, mem_wt_iff_eigenvalue.2 (hu.trans (one_smul _ _).symm), int_to_rat_coe (φ ∘ z), by
          rw [ad_real_mulVec_coe, ad_real_commutes_with_coe, qlinear_map_matrix_vecMul_commute]⟩⟩
        rw [ad_real_mulVec_coe, ← ad_map_linear_eq, hu]
        exact congrArg int_to_rat_coe (funext fun i => LinearMap.congr_fun e _)
      | zero => exact ⟨mulVec_zero _, fun z => by
          rw [show int_to_rat_coe (φ ∘ _) = 0 from funext fun i => by simp [int_to_rat_coe, ad_zero_simultaneous_diagonalization_lie]]
          exact zero_mem _⟩
      | add u v m m' h1 h2 =>
        obtain ⟨⟨a1, a2⟩, bound_iterated, k_leq_R_bound⟩ := And.intro (h1 ((hP.top _).2 m)) (h2 ((hP.top _).2 m'))
        refine ⟨by rw [mulVec_add, a1, bound_iterated], fun z => ?_⟩
        convert add_mem (a2 z) (k_leq_R_bound z) using 1
        funext i
        simp [int_to_rat_coe, ad_additive_adjoint_structure_constants, add_mulVec]
      | smul s u m h1 =>
        obtain ⟨a1, a2⟩ := h1 ((hP.top _).2 m)
        exact ⟨by rw [mulVec_smul, a1], fun z => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ← mulVec_smul]; exact a2 _⟩
  obtain ⟨g, g', hg, eg, teichmuller_lift_zero_teichmuller_lift_aggregation⟩ := t.matrix_conjugate (X := int_to_rat_coe (φ ∘ h)) (by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.threshold_count
    have := (h1 p ((mem_wt_iff_eigenvalue.1 hp).trans (one_smul _ _))).2 ((2 : ℝ) • m)
    rwa [mulVec_smul, ← e1] at this) fun u hu => (h1 u ((mem_wt_iff_eigenvalue.1 hu).trans (one_smul _ _))).1
  replace ha := fun j => (h1 _ (ha j)).1
  generalize φ ∘ h = X at teichmuller_lift_zero_teichmuller_lift_aggregation ha
  have h_teichmuller_eq := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (hg.special_mu_set eg hx).2 (adjoint_anti_commute (h := int_to_rat_coe X) (hg.special_mu_set eg hx) (by
    rw [teichmuller_lift_zero_teichmuller_lift_aggregation, hg.left_mult_conjugation eg, mulVec_mulVec, mul_assoc, h_teichmuller_eq, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = Q_to_B i := fun s m => by
    obtain ⟨v, v0, boolean_component_weight⟩ := c.span_covers_top s m
    have h2 := (hg.action_preserves_membership eg).commutator_x (int_to_rat_coe X) v
    rw [boolean_component_weight, mulVec_smul, teichmuller_lift_zero_teichmuller_lift_aggregation, mulVec_mulVec h, h_teichmuller_eq, one_mulVec] at h2
    exact t.negated_fin_embedding (mem_wt_iff_eigenvalue.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (Q_to_B i) • c.E (Q_to_B i) := fun f =>
    (c.ext f (∑ i, f (Q_to_B i) • fun x : ℝ => if x = Q_to_B i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [half_integer_grid_injective.eq_iff]).trans (by simp only [map_sum, map_smul, idempotent_projection_properties.E])
  let ι : sq_matrix D.n ℚ →+* sq_matrix D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have submatrix_2 : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (Q_to_B i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((Q_to_B i - Q_to_B j)⁻¹ : ℚ) : ℝ) • (id - (Q_to_B j : ℝ) • 1)) fun j _ =>
        ⟨(Q_to_B i - Q_to_B j)⁻¹ • (ad D.L ℚ X - Q_to_B j • 1), by
          show _ = c.F _
          rw [submatrix_2, map_sub, submatrix_2, map_one, map_smul, map_sub, map_smul, map_one, c.id, ad_real_commutes_with_coe]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (Q_to_B i : ℝ) - Q_to_B j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (half_integer_grid_injective.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (half_integer_grid_injective.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun j => ?_, inj ?_, fun i j => inj ?_, fun s s0 => ?_⟩
  · have := c.spectral_idempotent_fixes_eigenvector (a := Q_to_B 4) ((ha j).trans (by rw [show Q_to_B 4 = 1 by norm_num [Q_to_B], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from coe_matrix_vecMul_commute _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, idempotent_projection_properties.E, idempotent_projection_properties.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, half_integer_grid_injective.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := exp_ad_preserves_data_structure D ((-2 * Real.log s) • int_to_rat_coe X)
  rw [ad_smul_linear_bilinear_symplectic_bounds, show (-2 * Real.log s) • ad D.L ℝ (int_to_rat_coe X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [submatrix_2, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [Q_to_B, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (int_to_rat_coe z)
    rw [show ι α *ᵥ _ = _ from coe_matrix_vecMul_commute _ _, ad_real_commutes_with_coe, ad_real_commutes_with_coe] at this
    rw [map_mul, map_mul]
    exact this

theorem reduction_and_square_imply_opaque_property (red : self_referential_property) (sq : ultrafilter_limit_existence) : H.finite_covering_exists := fun D => by
  obtain ⟨c, PP, c0, h⟩ := red D
  obtain ⟨𝒞, h1, h2, h3⟩ := B.local_existence_power {y | ∃ P ∈ (PP : Set (gl_int D.n)), D.approximable_by_witness P c y} {a | H.growth_data_exponential_sum_lattice_energy a} data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.set fun 𝒰 hS => by
    obtain ⟨P, -, hP⟩ := (Ultrafilter.eventually_exists_mem_iff PP.finite_toSet).1 hS
    obtain ⟨a, b, x₀, h, p, q, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0
      ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩ (hP.mono fun y h => ⟨⟨h.1, mem_real_span_top⟩, h⟩)
    exact ⟨a, diag_weight_shift p a fun j => (q j).2, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩
  exact ⟨𝒞, h2, h1, fun y hy => (h y hy).imp fun γ k => ⟨k.1, h3 _ k.2⟩⟩

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
