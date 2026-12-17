import Proofs.integral_lifting_symplectic

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.ideal_saturation_main_theorems
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S
open matrix_quadratic_form_bounds (fin_g_coproduct anti_commutes_with_J matrix_over cast_to_complex omega_is_good multiplicative_submultiplicative chain_threshold_structure)
open theta_series_lie_algebra (g_inverse_lipschitz delta_i fixes_low_vectors stabilizes_low_vectors)
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ μ' : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)

theorem diophantine_union {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Set G, T.Finite ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨_, Set.finite_range t, fun x q => ⟨_, ⟨⟨_, x, q, rfl⟩, rfl⟩, h _ _ _ _ (k _)⟩⟩
theorem eqv_implies_congruent_mod {N : ℕ} {γ γ' : gl_int n} (h : gl_int_to_matrix_R (ZMod N) γ = gl_int_to_matrix_R (ZMod N) γ') : congruent_mod_n N (γ⁻¹ * γ').1 1 := fun i j => by
  have := gl_int_to_matrix_R_mul (R := ZMod N) γ⁻¹ γ'
  rw [← h, (gl_int_to_matrix_R_inv γ).2, ← gl_int_to_matrix_R_one] at this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
  exact congrFun (congrFun this i) j
theorem ratio_preserves_divisibility {γ γ' : gl_int n} (h : preserves_structure D μ₀ (γ.1.map Int.cast)) (h' : preserves_structure D μ₀ (γ'.1.map Int.cast)) :
    preserves_structure D μ₀ ((γ⁻¹ * γ').1.map Int.cast) := by
  obtain ⟨i, i'⟩ := gl_int_to_matrix_R_inv (R := ℝ) γ
  rw [show Matrix.map _ _ = _ from gl_int_to_matrix_R_mul γ⁻¹ γ']
  refine ⟨by rw [det_mul]; exact mul_ne_zero (isUnit_det_of_right_inverse i').ne_zero h'.1, (parabolic_automorphism_structure.action_preserves_membership h.2.1 i).mul h'.2.1, fun s m => ?_, ?_⟩
  · rw [← mulVec_mulVec, h'.2.2.1 s m]
    conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, i', one_mulVec]
  · have c : ∀ u v : sq_matrix n ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal := fun u v => Matrix.map_mul (f := ofRealHom)
    simp only [c, ← mulVec_mulVec]
    rw [← Set.image_image (fun μ => (gl_int_to_matrix_R ℝ γ⁻¹).map ofReal *ᵥ μ), h'.2.2.2]
    conv_lhs => rw [← h.2.2.2, Set.image_image]
    simp only [mulVec_mulVec, ← c, i', Matrix.map_one ofReal ofReal_zero ofReal_one, one_mulVec, Set.image_id']
def atom_collection (M : ℕ) : Subgroup (gl_int n) where
  carrier := {γ | ∃ β ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∃ δ ∈ B.D.tag_of M, projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) (int_vec_to_rat γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [diagonal_mul_2, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_mul _ _, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_mul _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [diagonal_one_root_group_frobenius, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_one, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_one]; exact bounded_homogeneous_vanishing e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.action_preserves_membership (diagonal_inv β).2 (is_unit_inverse δ).2 (is_unit_inverse _).1⟩
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (h₀ : μ₀ ∈ special_mu_set D)
include a
theorem membership_in_translated_set_iff (m : μ ∈ affine_set D μ₀) {z} : z ∈ augmented_filter_structure.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) (e.σ μ) ↔
    ∃ s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ)), μ + s ∈ affine_set D μ₀ ∧ z = e.σ (μ + s) := by
  obtain ⟨x, u, v⟩ := sigma_mu_in_BX e m
  have k : ∀ s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ)), map_int_poly_to_rat ℂ e.α *ᵥ (I • (μ + s)) = unit_conjugate (e.σ μ).2 := fun s o => by
    rw [u, mulVec_smul, mulVec_smul, mulVec_add, a_le_t_minus_invR_times_J_t_eq_one e (subset_G o), add_zero]
  constructor
  · rintro ⟨⟨integer_matrix_one, total_scale⟩, -, power_p_minus_one_in_closure⟩
    obtain ⟨s, o, hs⟩ := (of_eq_map_ex e).le total_scale
    replace o := Submodule.smul_mem _ (2 * I)⁻¹ o
    have four_vector_interleave : z.2 = (e.σ μ).2 := funext fun i => by
      have : B.shifted_value z - B.shifted_value (e.σ μ) = 0 := (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) power_p_minus_one_in_closure
      simpa [augmented_filter_structure.shifted_value, transfer_structure_congruence.probability_x, sub_eq_zero] using congrFun this (B.e (.inr i))
    exact ⟨_, o, (sigma_mem_BX_iff_conditions e).2 ⟨⟨integer_matrix_one, four_vector_interleave ▸ x.2⟩, by rw [k _ o, four_vector_interleave], by rw [smul_add, smul_inv_smul₀ (by simp), map_add, hs, ← v, add_sub_cancel]⟩⟩
  · rintro ⟨s, o, m', rfl⟩
    obtain ⟨x', u', v'⟩ := sigma_mu_in_BX e m'
    have w : (e.σ (μ + s)).1 ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) (e.σ μ).1 :=
      ⟨x'.1, (of_eq_map_ex e).ge ⟨_, Submodule.smul_mem _ (2 * I) o, by rw [v, v', smul_add, map_add, add_sub_cancel_left]⟩⟩
    obtain ⟨S, -, hS⟩ := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ x.1).2.2.2.2.2 𝔲 e.witt_trunc_lift.1).2.2.2.subset w
    refine ⟨w, (B.prod_card_bound.2.1 _ _).2 ⟨B.pi_single_one_degree_bound.2.2.2.2.1.mapsTo x'.1.2, x'.2⟩, ?_⟩
    rw [augmented_filter_structure.shifted_value, augmented_filter_structure.shifted_value, show (e.σ (μ + s)).2 = (e.σ μ).2 from funext fun i => ofReal_injective (congrFun (u'.trans (k s o)) i),
      show delta_i (e.σ (μ + s)).1 = delta_i (e.σ μ).1 by rw [hS]; ext; simp [delta_i, theta_series_lie_algebra.corner_pair], sub_self]
    exact zero_mem _
theorem six_zero_instance (x : full_theorem_hypotheses) : ring_structure_axiom := by
  intro n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨N, hN, l⟩ := lift e a h₀
  refine subset_of_null_is_null (and_of_null_sets (a.b.base_data_prop g) (hensel_lemma_style e a h₀)) ?_
  rintro M hM ⟨⟨c, 𝒯, G⟩, d⟩
  have b := a.b.ps_val_galois g r M c 𝒯 G
  have p : ∀ {β}, β ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M → fixes_low_vectors β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, ∀ β ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∀ δ ∈ B.D.tag_of M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.gamma_component_divisibility β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := mul_inv_cancel_2 e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.gamma_component_divisibility β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, e.σ μ' ∈ augmented_filter_structure.jet_universe_contains_special_set M {e.σ μ} ↔ ∃ γ ∈ atom_collection e M, μ' = map_int_poly_to_rat ℂ (int_vec_to_rat γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.symplectic_embedding_axioms_2 g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.gram_det_bounds _).1]
        rw [← ((a.l.complex_conjugation_axioms_2 g r _ (sigma_mu_in_BX e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (diagonal_inv β).2, ((a.G.f.gram_det_bounds _).2.2.1 _).1])
        (by simp only [w, multiplicative_action_instance]; rw [mulVec_mulVec, (gl_int_to_matrix_R_inv δ).2, one_mulVec]))
      have := R.mul R'
      rw [(diagonal_inv β).1, (is_unit_inverse δ).1] at this
      obtain ⟨γ, rfl⟩ := unit_rational_lifts_to_integral i i' this.one_2
      have v := R.co_exp_ad_eq_xi a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, sigma_injective e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.co_exp_ad_eq_xi a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine ⟨atom_collection e M, ⟨fun γ ⟨β, s, δ, t, R⟩ => R.gamma_in_level3_implies_L_property a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩,
    fun γ h => h, fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := diophantine_union (Q := fun γ => ∃ (β : multiplicative_submultiplicative (g + r)) (δ : gl_int B.D.n), fixes_low_vectors β ∧ almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ ∧
      projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) (int_vec_to_rat γ)) (fun γ _ => gl_int_to_matrix_R (ZMod N) γ) fun γ i γ' i' h => l _ (ratio_preserves_divisibility i i') (by simpa using ratio_preserves_divisibility i' i) (eqv_implies_congruent_mod h)
    obtain ⟨S, hS⟩ := b.fin
    choose β δ p1 p2 two_pow_le_ack_three using fun (γ : gl_int n) (h : ∃ (β : multiplicative_submultiplicative (g + r)) (δ : gl_int B.D.n), fixes_low_vectors β ∧ almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ ∧
      projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) (int_vec_to_rat γ)) => h
    choose t t1 _ t2 using fun β h => (hS β h).2
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := diophantine_union (Q := (· ∈ atom_collection e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), gl_int_to_matrix_R (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, eqv_implies_congruent_mod (congrArg Prod.snd h)⟩, by
        rw [diagonal_mul_2, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_mul _ _, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_mul _ _]
        exact ((two_pow_le_ack_three γ i).action_preserves_membership (diagonal_inv _).2 (is_unit_inverse _).2 (is_unit_inverse _).1).mul (two_pow_le_ack_three γ' i')⟩
    refine ⟨_, f.image2 (· * ·) f', fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Set.mem_image2_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [ring_hom_maps_integer_cast]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (membership_in_translated_set_iff e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, ad_action_additive_formula e a m h₀ (subset_G o), ← ring_hom_maps_integer_cast]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, ad_action_additive_formula e a m h₀ (subset_G o), ← ring_hom_maps_integer_cast] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.co_exp_ad_eq_xi a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← matrix_map_rat_cast_mul, (is_unit_inverse γ).2, matrix_map_rat_cast_one, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (membership_in_translated_set_iff e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end automorphic_transfer_framework.ideal_saturation_main_theorems
