import Proofs.compatible_embedding_lifting
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.adic_lifting_conditions
open NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open MvPolynomial hiding constantCoeff
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {l N p : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} {v : transcendental_witness p} {y : vec_2 D.n ℝ}
  {i : Fin (C.r 3)} {j : Fin W.n} {κ : 𝓞 K →+* v.V}

theorem isunit_equiv_mod_p {h} : submodule_extension_structure v C h y ↔ ∃ i, ∃ c : matrix_inverse_data v C i y, IsUnit (eval (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h) := exists_congr fun i =>
  exists_prop.symm.trans (exists_congr fun c => by
    rw [v.V.valuation_eq_one_iff, ← aeval_eq_eval]
    exact (congrArg (v.V.valuation · = 1) (aeval_algebraMap_apply ℂ (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h)).to_iff)
theorem for_symmetric_group (c : matrix_inverse_data v C i y) : (⟨_, c.2.2.1 i⟩ : v.V) = 1 := Subtype.ext (div_self c.2.1)
variable (A : W.main_axioms_valuation_subring_equivalence H N)
include A
theorem ev_substitution_composition (k : ∀ a, (κ a : ℂ) = (a : K)) (c : matrix_inverse_data v C i y) (G) :
    W.set_indicator_representation y (eval₂ W.κ (W.f i) G) (eval₂ κ (fun l => ⟨_, c.2.2.1 l⟩) G : v.V) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, k]; exact A.relation_kappa_a c.1 a
  | add _ _ a b => rw [eval₂_add, eval₂_add]; exact a.add b
  | mul_X _ l a => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; exact a.mul (A.theta_ratio_membership c.1 c.2.1 l)
theorem lifted_char_poly_eval (b : W.S j) : ∃ (d : ℕ) (G : MvPolynomial _ (𝓞 K)) (u : W.S j), IsUnit u ∧ (G * W.U j).IsHomogeneous d ∧
    (u * b).1 = eval₂ W.κ (W.f (W.i j)) (G * W.U j) := by
  have n : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have n' := (A.gen j).2.1
  have m : W.h (W.i j) j 1 ∈ (eval₂Hom W.κ (W.f (W.i j))).range := ⟨W.U j, rfl⟩
  obtain ⟨k, G, e⟩ := (A.s_le_t_pow (S := alpha_mul_w_zero _ _ (mul_mem (natCast_mem _ N) m))).2 ⟨⟨fun a => subring_le_integral_closure_integral_extension_automorphism _ ⟨.C a, eval₂_C _ _ _⟩,
    fun l => subring_le_integral_closure_integral_extension_automorphism _ ⟨X l, eval₂_X _ _ _⟩⟩, ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ n]⟩,
    1, by rw [pow_one, mul_inv_cancel_right₀ n']; exact natCast_mem _ N⟩ b.2
  obtain ⟨d, G', g, e'⟩ := of_constant_weight W.κ (W.f (W.i j)) (i := W.i j) (div_self (A.zeta_one_nonzero j)) G
  obtain ⟨d', g'⟩ := (A.gen j).2.2.1
  obtain ⟨-, u, u'⟩ := (A.s_le_t_pow (j := j)).1 le_rfl
  have w := IsUnit.of_mul_eq_one (a := (⟨_, A.h_in_S_j j⟩ : W.S j)) ⟨_, u'⟩ (Subtype.ext (mul_inv_cancel₀ n'))
  refine ⟨_, G', _, w.mul (((IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, u⟩ (Subtype.ext (mul_inv_cancel₀ n))).mul w).pow k), g.mul g', ?_⟩
  rw [eval₂_mul, mul_comm (eval₂ _ _ G'), show eval₂ _ _ G' = _ from e'.trans e, mul_assoc]
  rfl
variable [Fact p.Prime] (P : W.valuation_subring_properties N v)
include P
theorem g_S_bound (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (block_to_move_alt : function_growth_property) (iterated_power_tower_bounded_height_finiteness : specialized_data_property) (sat : localization_property) {r m₀ c} (de : nonvanishing_existence v C r m₀ c ⊤) : ∀ a ∈ W.is_compatible_with_data v 3, ∀ i f, total_variable_type a i f →
    ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k → (∃ y, submodule_extension_structure v C (h.map (Int.castRingHom _)) y) →
      ¬ (p : a.R) ∣ aeval f h := by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf k Q hQ ⟨y₀, u₀⟩ dvd_map
  have ev : ∀ {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) x c x', (∀ l, g (x l) = c * x' l) → g (aeval x Q) = c ^ k * aeval x' Q :=
    fun g x c x' e => (DFunLike.congr_fun (comp_aeval x g.toIntAlgHom) Q).trans ((congrArg (aeval · Q) (funext e)).trans (eval2_homogeneous_scaling_compatible_embedding_lifting hQ _ c x'))
  obtain ⟨q, hq⟩ := h.cp.2.2.2 _ ((ev (ι.comp δ.φ) _ _ _ (co A P sat h cf)).symm ▸ dvd_map.mul_left _ : _ ∣ (ι.comp δ.φ) _)
  have pr := (Ideal.Quotient.isDomain_iff_prime _).1 δ.to_onnf_abbrev.2.2
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := (block_to_move_alt _ Unit (fun _ => R) (fun _ => δ.φ) fun _ => etale_and_subring A etale_eval2_hom_property δ).1 () 1 _ pr pr.one_notMem
  obtain ⟨x, y₁, t, u⟩ := (iterated_power_tower_bounded_height_finiteness _ _ _ _ W _ H N A p v P _ R δ).2.2.2 R (.id R) δ.to_onnf_abbrev _ (mt mem_span_singleton.2 bound_iterated)
  replace t : W.triplet_structure y₁ (orbit_embedding v (x.comp δ.φ)) := t.lift_zmod_equidistribution_approximation δ.left_right_mul.le
  obtain ⟨d, G, w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := lifted_char_poly_eval A b
  have a1_2 : ∀ a, (((x.comp δ.φ).comp (kappa_injective A _) a : v.V) : ℂ) = (a : K) := fun a => (t _).is_lift_unique (A.relation_kappa_a t.lift_zero_mem a)
  generalize (x.comp δ.φ).comp (kappa_injective A _) = κ at a1_2
  have smul_linear_map : ∀ y (ε : W.S δ.j →+* v.V) (t : W.triplet_structure y (orbit_embedding v ε)), ε (w * b) = eval₂ κ (fun l => ⟨_, (A.prod_pow_units t).2.2.1 l⟩) (G * W.U δ.j) :=
    fun y ε t => Subtype.ext ((t _).is_lift_unique (W_cubed_zero ▸ ev_substitution_composition A a1_2 (A.prod_pow_units t) _))
  obtain ⟨i₀, c₀, u₀⟩ := isunit_equiv_mod_p.1 u₀
  obtain ⟨_, α, -, -, -, -, u'⟩ := de (k + d) _ _ ((hQ.map _).mul (isHomogeneous_X_pow i₀ d)) ((isHomogeneous_X_pow (W.i δ.j) k).mul (w_of_WEx_identity.map κ))
    ⟨y₀, ⟨c₀.1, L.mem_real_span_top⟩, isunit_equiv_mod_p.2 ⟨i₀, c₀, by rwa [map_mul, map_pow, eval_X, for_symmetric_group c₀, one_pow, mul_one]⟩⟩
    ⟨y₁, ⟨t.lift_zero_mem, L.mem_real_span_top⟩, isunit_equiv_mod_p.2 ⟨_, A.prod_pow_units t, by
      rw [map_mul, map_pow, eval_X, for_symmetric_group (A.prod_pow_units t), one_pow, one_mul, eval_map, ← smul_linear_map _ _ t, map_mul]
      exact (w_of_EE_identity.map _).mul u⟩⟩
  obtain ⟨i₂, c₂, u'⟩ := isunit_equiv_mod_p.1 u'
  rw [map_mul, map_mul, map_mul, eval_map, eval_map, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at u'
  obtain ⟨⟨u1, -⟩, -, double_submodule_via_product⟩ := u'
  have inv_apply_2 : ∀ a (z : v.V), IsUnit z → W.set_indicator_representation (transpose_2 α c) a z → a⁻¹ ∈ W.NonnegMulHom (transpose_2 α c) v.V.toSubring := fun a z u e => (mem_integral_closure_subring_iff c₂.1).2
    ⟨_, map_units_inv v.V.subtype u.unit ▸ u.unit⁻¹.1.2, A.action_preserves_membership e (u.map v.V.subtype).ne_zero⟩
  obtain ⟨ε, t'⟩ := weierstrass_hyp_of_approximation v fun _ m => (mem_integral_closure_subring_iff c₂.1).1 (A.pS_alpha_le_S positive_d ((A.reg _ c₂.1 _).1 c₂.2.1).1
    (fun a => (mem_integral_closure_subring_iff c₂.1).2 ⟨_, (κ a).2, (a1_2 a).symm ▸ A.relation_kappa_a c₂.1 a⟩) (inv_apply_2 _ N (map_natCast (x.comp δ.φ) N ▸ (IsUnit.of_mul_eq_one
      ⟨_, (A.s_le_t_pow.1 le_rfl).2.1⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map _) (cong_app_nat c₂.1 N))
    (fun l => (mem_integral_closure_subring_iff c₂.1).2 ⟨_, c₂.2.2.1 l, A.theta_ratio_membership c₂.1 c₂.2.1 l⟩)
    (inv_apply_2 _ _ (isUnit_of_mul_isUnit_right (eval₂_mul κ _ ▸ double_submodule_via_product)) (ev_substitution_composition A a1_2 c₂ _)) (A.pS_one_equals_S.ge m))
  have c₃ := A.prod_pow_units t'
  have sc : ∀ l, (⟨_, c₃.2.2.1 l⟩ : v.V) = ⟨_, c₃.2.2.1 i₂⟩ * ⟨_, c₂.2.2.1 l⟩ := fun l =>
    Subtype.ext ((mul_comm _ _).trans (div_mul_div_cancel₀ c₂.2.1)).symm
  have wronskian_growth_bound := IsUnit.of_mul_eq_one _ ((sc _).symm.trans (for_symmetric_group c₃))
  let ρ := (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField v.V))).comp (IsLocalRing.residue v.V)
  have ub : IsUnit (ε (w * b)) := by rw [smul_linear_map _ ε t', funext sc, eval2_homogeneous_scaling_compatible_embedding_lifting w_of_WEx_identity]; exact (wronskian_growth_bound.pow d).mul double_submodule_via_product
  obtain ⟨z, e, -⟩ := k_leq_R_bound _ (ρ.comp ε) ((isUnit_of_mul_isUnit_right (map_mul ε w b ▸ ub)).map ρ).ne_zero
  refine (((wronskian_growth_bound.pow k).mul u1).map ρ).ne_zero ((congrArg ρ (ev ε (f_i_nonzero A _) _ _ fun l => (Subtype.ext ((t' _).is_lift_unique
    (A.theta_ratio_membership c₃.1 c₃.2.1 l))).trans (sc l))).symm.trans ((DFunLike.congr_fun e _).symm.trans ((congrArg z hq).trans ?_)))
  rw [map_mul, map_natCast, ← map_natCast ρ, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2
    (by simpa using v.lt)), map_zero, zero_mul]
omit A P

open MvPowerSeries (constantCoeff) in
theorem combined_symplectic_specialization_result (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (exists_compl_x : p_adic_completion_uniqueness) (block_to_move_alt : function_growth_property) (iterated_power_tower_bounded_height_finiteness : specialized_data_property) (sat : localization_property) : product_ideal_membership_ideal_membership_bounds := fun D C s K W _ H N A p _ v P T o m e r m₀ c span_of_algebra_map_image trace_zero_sl2_subalgebra de pair_relation_preserves_integrality =>
  ⟨g_S_bound A P etale_eval2_hom_property block_to_move_alt iterated_power_tower_bounded_height_finiteness sat de, by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf x y E I τ on matrix_entry_bound_conjTranspose
  obtain ⟨τ', t1, t2⟩ := span_of_algebra_map_image y τ matrix_entry_bound_conjTranspose.2.2.1
  have t : W.triplet_structure (o.pr y) (orbit_embedding v ((x.comp ι).comp δ.φ)) := ((h.on _ _ _).1 on).1.lift_zmod_equidistribution_approximation δ.left_right_mul.le
  let μ := MvPowerSeries.map (σ := Fin (T.n + 1)) v.V.subtype
  let θ := τ'.comp (inclusion t.le)
  have cc : ∀ a, constantCoeff (θ a) = x (ι (δ.φ a)) := fun a => (t1 _).trans (t a).2.2
  have frobenius_lift_degree_bound_result : ∀ l, θ (f_i_nonzero A _ l) * τ (m.z (e (W.i δ.j))) = τ (m.z (e l)) := fun l =>
    ((t2 _ (A.prod_pow_units t).2.1).2 1 l (inclusion t.le (f_i_nonzero A _ l)) (by rw [map_one]; rfl)).trans (by simp)
  have t_is_divisible_by_p : ∀ l, τ (m.z l) ∈ μ.range := fun l => ⟨fun d => ⟨_, pair_relation_preserves_integrality y I τ matrix_entry_bound_conjTranspose l d⟩, rfl⟩
  obtain ⟨⟨evaluate_over_D, χ, m1, double_poly_map⟩, -, complex_analytic_bound, -⟩ := matrix_entry_bound_conjTranspose
  obtain ⟨l₀, ad_J_is_idempotent_cubed⟩ := Finsupp.support_nonempty_iff.2 fun z : χ = 0 => m.degree_eq_e.1.ne' ((m.degree_eq_e.2 χ m1).symm.trans (z ▸ map_zero _))
  obtain ⟨l₀, rfl⟩ := trace_zero_sl2_subalgebra l₀
  have u : IsUnit (∏ i ∈ χ.support, (⟨_, evaluate_over_D i⟩ : v.V) ^ χ i) := (v.V.valuation_eq_one_iff _).2 (by simpa [arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod] using double_poly_map)
  replace u := (isUnit_pow_iff (Finsupp.mem_support_iff.1 ad_J_is_idempotent_cubed)).1 (IsUnit.prod_iff.1 u _ ad_J_is_idempotent_cubed)
  rw [show (⟨_, evaluate_over_D (e l₀)⟩ : v.V) = x (ι (δ.φ (f_i_nonzero A _ l₀))) * ⟨_, evaluate_over_D _⟩ from Subtype.ext ((complex_analytic_bound _).symm.trans
    ((congrArg constantCoeff (frobenius_lift_degree_bound_result l₀)).symm.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (cc _) (complex_analytic_bound _)))))] at u
  obtain ⟨w, hw⟩ := (isUnit_of_mul_isUnit_right u).exists_left_inv
  let Y := (μ.range.comap θ).map (W.S δ.j).subtype
  have matrix_right_inverse : ∀ a, W.κ a ∈ Y := fun a => ⟨kappa_injective A _ a, ⟨.C _, (MvPowerSeries.map_C _ _).trans ((congrArg _ (cc _).symm).trans
    (integral_divisibility_right_factor (integral_preserved_by_ring_hom (θ.comp (kappa_injective A _)) (RingOfIntegers.isIntegral a))))⟩, rfl⟩
  have matrix_left_inverse : ∀ l, W.f (W.i δ.j) l ∈ Y := fun l => ⟨f_i_nonzero A _ l, unit_const_coeff_invertible_in_range Subtype.val_injective (t_is_divisible_by_p _) w
    ((complex_analytic_bound _).symm ▸ congrArg Subtype.val hw) ((frobenius_lift_degree_bound_result l).symm ▸ t_is_divisible_by_p _), rfl⟩
  have unit_shift_lemma : ∀ a ∈ Y, a ≠ 0 → a⁻¹ ∈ W.S δ.j → a⁻¹ ∈ Y := by
    rintro _ ⟨a, u, rfl⟩ n k
    have q : θ ⟨_, k⟩ * θ a = 1 := (map_mul _ _ _).symm.trans ((congrArg θ (Subtype.ext (inv_mul_cancel₀ n))).trans (map_one θ))
    exact ⟨⟨_, k⟩, unit_const_coeff_invertible_in_range Subtype.val_injective u _ (cc _ ▸ (map_mul _ _ _).symm.trans ((congrArg constantCoeff q).trans (map_one _)))
      (q.symm ▸ one_mem _), rfl⟩
  obtain ⟨-, u1, double_submodule_via_product⟩ := (A.s_le_t_pow (j := δ.j)).1 le_rfl
  obtain ⟨ε, q⟩ := E_diag_sandwich_identity μ (fun _ _ e => MvPowerSeries.ext fun d => Subtype.ext (congrFun e d)) θ fun a => by
    obtain ⟨b, u, e⟩ := A.s_le_t_pow.2 ⟨⟨matrix_right_inverse, matrix_left_inverse⟩, unit_shift_lemma _ (natCast_mem _ N) (Nat.cast_ne_zero.2 A.fin.2.2.1.ne') u1,
      unit_shift_lemma _ (eval2_mv_poly_in_S matrix_right_inverse matrix_left_inverse _) (A.gen _).2.1 double_submodule_via_product⟩ a.2
    exact (Subtype.ext e : b = a) ▸ u
  obtain ⟨Θ, rfl, e2⟩ := lifting_through_etale_algebraic_map (etale_and_subring A etale_eval2_hom_property δ) ε (x.comp ι) fun a => Subtype.ext ((congrArg constantCoeff (q a)).trans (cc a))
  obtain ⟨Θ, rfl, -⟩ := up exists_compl_x h Θ (by rw [main_structure_valuation_subgroup_factorization, ← map_natCast MvPowerSeries.C]; exact filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion.adic_complete_principal_lift P.pr.2.2.1)
  obtain rfl : constantCoeff.comp Θ = x := (up exists_compl_x h _ P.pr.2.2.1).unique e2 rfl
  have q' : ∀ l, θ (f_i_nonzero A _ l) = θ (f_i_nonzero A _ i) * (μ.comp Θ) (f l) := fun l => by
    rw [← q, ← q]; exact (congrArg (μ.comp Θ) (co A P sat h cf l)).trans (map_mul _ _ _)
  exact ⟨μ.comp Θ, fun r => ⟨fun d => (Θ r d).2, rfl⟩, fun j l => by rw [← frobenius_lift_degree_bound_result l, ← frobenius_lift_degree_bound_result j, q' l, q' j]; ring⟩⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.adic_lifting_conditions
