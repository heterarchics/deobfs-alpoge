import Proofs.group_like_projection_pair

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.A
open Matrix Filter Topology IsUltrametricDist almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module
open NormedSpace (exp)
open E (theta_linear_map submodule_extension_structure approx_pair_polynomial_approximation_bounds_2)
open lie_adjugation_intertwining (is_symplectic_form local_unipotent_approximation)
open E.mod_three_cancellation_stabilizer (beta_characterization_via_ring_hom submonoid_image_property compatible_embedding_structure)
open frobenius_lift_framework (map_int_to_rat)
variable {n l : ℕ} [Fact l.Prime] {L : structure_alt_jac n}

theorem generalized_height_transfer (mk : integral_extension_automorphism n) {Q : sq_matrix n ℤ} (hQ : (integer_cast_bound_at_level ℝ Q).PosDef) {s s' : sq_matrix n ℚ_[l]} (i : s' * s = 1)
    (q : sᵀ * integer_cast_bound_at_level ℚ_[l] Q * s = integer_cast_bound_at_level ℚ_[l] Q) {ι : Type} [Finite ι] (F : ∀ (R : Type) [CommRing R], sq_matrix n R → sq_matrix n R → ι → R)
    (f1 : ∀ (R : Type) [CommRing R] (S : Subring R) e e', monotone_predicate_le S e → monotone_predicate_le S e' → ∀ p, F R e e' p ∈ S)
    (f2 : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') e e' p, f (F R e e' p) = F R' (f.mapMatrix e) (f.mapMatrix e') p)
    (l_fixes_vector_c : ∀ (k : ℕ) u u', F ℚ_[l] (s ^ k * u) (u' * s' ^ k) = F ℚ_[l] u u') {ε : ℝ} (h : 0 < ε) :
    ∃ (e e' g g' : sq_matrix n ℚ) (k j : ℕ), 0 < j ∧ e * e' = 1 ∧ g * g' = 1 ∧ monotone_predicate_le (representable_by_polynomial l) (g * e') ∧ monotone_predicate_le (representable_by_polynomial l) (e * g') ∧
      F ℚ e e' = F ℚ g g' ∧ ‖s' ^ (k + j) * le_pow_base_bound ℚ_[l] (g * e') * s ^ k - 1‖ < ε := by
  obtain ⟨C, H⟩ := truncated_composition_in_kernel (l := l) mk hQ
  have integrable_fderiv_smul : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' G b using fun k : ℕ => H _ _ (integrable_fderiv_smul k) (inv_pow' q k)
  obtain ⟨X, -, φ, monomial_to_poly, tt⟩ := (isCompact_closedBall (0 : sq_matrix n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * le_pow_base_bound ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (G k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using f1 _ cartan_matrix_condition (of fun i j k => e k i j) (of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, F ℚ (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := l_integral_norm_one_is_integer (f1 _ _ _ _ (G k).s (G k).s' p) (by
      have m := f1 _ _ _ _ (matrix_norm_one_iff_subring.1 (G k).b) (matrix_norm_one_iff_subring.1 (G k).b') p
      rw [← l_fixes_vector_c k, ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (integrable_fderiv_smul k), one_mul, mul_one, ← f2] at m
      exact m)
    have v := hB p k
    rw [show F (ℕ → ℚ) (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = F ℚ (e k) (e' k) p from
      f2 _ _ (Pi.evalRingHom (fun _ : ℕ => ℚ) k) _ _ p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => F ℚ (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (monomial_to_poly (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  refine ⟨e k, e' k, e k', e' k', k, j + 1, j.succ_pos, (G k).inv, (G k').inv, (G k').s.mul (G k).s', (G k).s.mul (G k').s', eq,
    lt_of_eq_of_lt ?_ ((fiber_norm_scaling (G k).b' _).trans_lt d)⟩
  rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (le_pow_base_bound _ (e k)), ← map_mul, (G k).inv, map_one, one_mul, integrable_fderiv_smul, ← add_assoc, ← hj, map_mul]
  simp only [mul_assoc]

theorem hausdorff_completeness_eta (𝒩 : Submodule ℚ_[l] (sq_matrix n ℚ_[l])) {t : ℕ → ℚ_[l]} {a : ℕ → sq_matrix n ℚ_[l]} {X} (h : ∀ i, t i ≠ 0 ∧ 1 + t i • a i - 1 ∈ 𝒩)
    (ha : Tendsto a atTop (𝓝 X)) : X ∈ 𝒩 := 𝒩.closed_of_finiteDimensional.mem_of_tendsto ha (.of_forall fun i =>
  (𝒩.smul_mem_iff (h i).1).1 (add_sub_cancel_left 1 (t i • a i) ▸ (h i).2))

theorem high_rank_abelian_subalgebra {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {w : sq_matrix n ℚ_[l]} (a : parabolic_automorphism_structure L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ∃ y, (∀ 𝒩 : Submodule ℚ_[l] (sq_matrix n ℚ_[l]), (∀ m : ℕ, w ^ m - 1 ∈ 𝒩) → ad L ℚ_[l] y ∈ 𝒩) ∧
      (∀ G : Submonoid (sq_matrix n ℚ_[l]), w ∈ G → topologically_nilpotent_approx l G (ad L ℚ_[l] y)) ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, parabolic_automorphism_structure L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := theta_log_map (l := l) d
  obtain ⟨y, rfl⟩ := E.mod_three_cancellation_stabilizer.shift_deriv left_kernel_of_one_minus_eps X _ b (fun k => ⟨pow_ne_zero k p_adic_prime_nonzero, by rw [a1]; exact is_eigenvector_pow a _⟩) l_pow_tendsto_zero a2
  refine ⟨y, fun 𝒩 h => hausdorff_completeness_eta 𝒩 (fun k => ⟨pow_ne_zero k p_adic_prime_nonzero, by rw [a1]; exact h _⟩) a2,
    fun G m => topologically_nilpotent_approx.topologically_nilpotent_approx_limit (fun k => by rw [a1]; exact pow_mem m _) a2, fun z hz => ?_, fun s hs e => limit_commutator_implies_centralization d a1 a2 (by rw [hs y, e])⟩
  have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
  have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem bounded_preimage_under_nilpotent_map {V : is_symplectic_form n ℚ_[l]} {A : sq_matrix n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := by rintro _ ⟨x, m, rfl⟩; exact s x m
  have inj : ∀ x ∈ V.map A.mulVecLin, A *ᵥ x = 0 → x = 0 := by rintro _ ⟨x, m, rfl⟩; exact h x m
  have e := Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono (f := A.mulVecLin) le) (finrank_map_eq_of_injective_on inj)
  obtain ⟨C, -, hC⟩ := ((A * A).mulVecLin.domRestrict (V.map A.mulVecLin)).exists_antilipschitzWith
    (eq_bot_iff.2 fun x m => Subtype.ext (inj _ x.2 (h _ (le x.2) ((mulVec_mulVec _ _ _).trans m))))
  refine ⟨max 1 (C * ‖A‖), le_max_left _ _, fun x m => ?_⟩
  obtain ⟨y, my, eval_mv_poly_map⟩ := e.ge ⟨x, m, rfl⟩
  obtain ⟨z, lifting_with_ring_hom, rfl⟩ := e.ge my
  replace eval_mv_poly_map : A *ᵥ A *ᵥ z = A *ᵥ x := eval_mv_poly_map
  have d : dist z 0 ≤ C * dist ((A * A) *ᵥ z) ((A * A) *ᵥ 0) := hC.le_mul_dist ⟨z, lifting_with_ring_hom⟩ 0
  rw [mulVec_zero, dist_zero_right, dist_zero_right, ← mulVec_mulVec, eval_mv_poly_map] at d
  exact ⟨z, le lifting_with_ring_hom, d.trans ((mul_le_mul_of_nonneg_left (matrix_vector_norm_submultiplicative A x) C.2).trans ((mul_assoc _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))), by rw [mulVec_sub, eval_mv_poly_map, sub_self]⟩

section
variable {π π' : sq_matrix n ℚ_[l]}
theorem ad_transfer_to_pi_pi_prime {W : is_symplectic_form n ℚ_[l]} {v : sq_matrix n ℚ_[l]} (h : close_to_one_condition L W v) (k : ∀ x ∈ W, ad L ℚ_[l] x ∈ topologically_generates π π') : theta_series_lie_algebra L π π' v :=
  group_like_iff_shift_in_subalgebra.2 ⟨h.1, NonUnitalAlgebra.adjoin_le (S := topologically_generates π π') (by rintro _ ⟨x, m, rfl⟩; exact k x m) h.2.2⟩
variable (L π π') in
def polynomial_closure (ζ : sq_matrix n ℚ_[l]) : Prop := theta_series_lie_algebra L π π' ζ ∧ ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 ∧ ∀ g, theta_series_lie_algebra L π π' g → g * ζ = ζ * g
theorem polynomial_closure.action_preserves_membership {ζ : sq_matrix n ℚ_[l]} (h : polynomial_closure L π π' ζ) : ‖ζ‖ ≤ 1 ∧ ∃ ζ', polynomial_closure L π π' ζ' ∧ ζ * ζ' = 1 := by
  obtain ⟨ζ', i, b, b'⟩ := unit_near_one_has_bounded_inverse (h.2.1.trans_lt (pow_lt_one₀ height_zero_real.le height_one_real two_ne_zero))
  refine ⟨b, ζ', ⟨h.1.action_preserves_membership i, ?_, fun g a => ?_⟩, i⟩
  · rw [norm_sub_rev, show 1 - ζ' = (ζ - 1) * ζ' by rw [sub_mul, i, one_mul]]
    exact (fiber_norm_scaling b' _).trans h.2.1
  · rw [← mul_one (ζ' * g), ← i, ← mul_assoc, mul_assoc ζ', h.2.2 g a, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
theorem polynomial_closure.one_2 : polynomial_closure L π π' 1 := ⟨theta_series_lie_algebra.one_2, by simp, by simp⟩
variable (L π π') in
def lifting_with_ring_hom (H : Submonoid (sq_matrix n ℚ_[l])) : Submonoid (sq_matrix n ℚ_[l]) where
  carrier := {g | ∃ α ∈ H, theta_series_lie_algebra L π π' α ∧ ∃ ζ, polynomial_closure L π π' ζ ∧ g = α * ζ}
  one_mem' := ⟨1, one_mem _, theta_series_lie_algebra.one_2, 1, polynomial_closure.one_2, (one_mul 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, a, ζ, z, rfl⟩ ⟨β, m', a', ξ, z', rfl⟩
    refine ⟨_, mul_mem m m', a.mul a', ζ * ξ, ⟨z.1.mul z'.1, ?_, fun g b => by
      rw [← mul_assoc, z.2.2 g b, mul_assoc, z'.2.2 g b, mul_assoc]⟩, by
      rw [mul_assoc, ← mul_assoc ζ, ← z.2.2 β a', mul_assoc, mul_assoc]⟩
    rw [show ζ * ξ - 1 = ζ * (ξ - 1) + (ζ - 1) by noncomm_ring]
    exact norm_add_le_of_norm_le ((coordinate_cell z.action_preserves_membership.1 _).trans z'.2.1) z.2.1
theorem ad_membership_in_extended_submonoid (H : Submonoid (sq_matrix n ℚ_[l])) {c : vec_2 n ℚ_[l]} (li : ad L ℚ_[l] c ∈ topologically_generates π π') (f : π' *ᵥ c = c) :
    topologically_nilpotent_approx l (lifting_with_ring_hom L π π' H) (ad L ℚ_[l] c) := fun ε e => by
  have p2 := pow_pos (height_zero_real (l := l)) 2
  filter_upwards [reversed_projection (l := l) ‖c‖ p2, reversed_projection (l := l) (‖c‖ ^ 2) (mul_pos e p2)] with k matrix_right_inverse matrix_left_inverse
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k p_adic_prime_nonzero
  obtain ⟨h, -, r, scaled_lambda, b⟩ := exp_adjoin_unit_approximation (L := L) (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) (Submodule.mem_span_singleton_self c))
    (by rw [norm_smul, norm_pow]; exact matrix_right_inverse.le)
  have ceil_t_pow : ∀ {p p' : sq_matrix n ℚ_[l]}, ad L ℚ_[l] c ∈ topologically_generates p p' → theta_series_lie_algebra L p p' _ := fun m => ad_transfer_to_pi_pi_prime h fun x a => by
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [ad_smul_linear_bilinear_symplectic_bounds]; exact SMulMemClass.smul_mem d m
  refine ⟨ad L ℚ_[l] c + ((l : ℚ_[l]) ^ k)⁻¹ • r, ⟨1, one_mem _, theta_series_lie_algebra.one_2, _, ⟨ceil_t_pow li, unit_approx_one_bound h, fun g a =>
    (ceil_t_pow (p := g) (p' := 0) ⟨by rw [a.1 c, a.span_implies f], mul_zero _⟩).2.1.symm⟩, ?_⟩, ?_⟩
  · rw [one_mul, scaled_lambda, smul_add, smul_inv_smul₀ t0, ad_smul_linear_bilinear_symplectic_bounds, add_assoc]
  · rw [add_sub_cancel_left, norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 t0)]
    rw [norm_smul, mul_pow, pow_two ‖(l : ℚ_[l]) ^ k‖, mul_assoc] at b
    rw [← norm_pow] at matrix_left_inverse
    exact lt_of_mul_lt_mul_right (b.trans_lt ((mul_lt_mul_of_pos_left matrix_left_inverse (norm_pos_iff.2 t0)).trans_eq (mul_assoc _ _ _).symm)) p2.le
end

theorem power_near_identity_norm_bound {ζ : sq_matrix n ℚ_[l]} (h : ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) (N : ℕ) : ‖ζ ^ l ^ N - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (N + 1) := by
  have p0 := height_zero_real (l := l)
  induction N with
  | zero => simpa using h.trans (pow_le_of_le_one p0.le height_one_real.le two_ne_zero)
  | succ N ih =>
    obtain ⟨c, d, e⟩ := nat_pow_le_exp (ih.trans (pow_le_one₀ p0.le height_one_real.le)) l
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at e
    rw [e, add_assoc, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ_[l], pow_succ' _ (N + 1)]
    exact norm_add_le_of_norm_le ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ih p0.le)) ((norm_mul_le _ _).trans (mul_le_mul
      (d.trans (ih.trans (pow_le_of_le_one p0.le height_one_real.le N.succ_ne_zero))) ih (norm_nonneg _) p0.le))

omit [Fact l.Prime] in
theorem mem_set_iff_norm_and_coprime {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {γ : gl_int D.n} : γ ∈ D.tag_of M ↔ γ ∈ D.tag_of 1 ∧ integer_cast_bound_at_level (ZMod M) γ.1 = 1 := by
  rw [(field_property_instance D M).1, (field_property_instance D 1).1, ← sub_eq_zero, ← map_one (integer_cast_bound_at_level (ZMod M)), ← map_sub, ← Matrix.ext_iff]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ => one_dvd _⟩, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 (h.2 i j)⟩,
    fun h => ⟨h.1.1, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (h.2 i j)⟩⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {π π' : sq_matrix D.n ℚ} (r : projection_pair_data D.L π π')
include r
theorem approximation_density_of_fixed_points {M : ℕ} (M0 : 0 < M) (sp : ∀ x, π *ᵥ x = x → ad D.L ℚ x ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.tag_of 3, theta_series_lie_algebra D.L π π' (gl_int_to_matrix_R ℚ γ) ∧ A = gl_int_to_matrix_R ℚ γ - 1}) :
    ∃ ε > 0, ∀ g, theta_series_lie_algebra D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') g → ‖g - 1‖ ≤ ε → ∀ ε' > 0,
      ∃ g' ∈ lifting_with_ring_hom D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') (beta_characterization_via_ring_hom l (D.tag_of M)), ‖g' - g‖ < ε' := by
  have derivation_expansion : ∀ S : Submodule ℚ_[l] (sq_matrix D.n ℚ_[l]), (∀ γ ∈ D.tag_of 3, theta_series_lie_algebra D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') (gl_int_to_matrix_R ℚ_[l] γ) → gl_int_to_matrix_R ℚ_[l] γ - 1 ∈ S) →
      ∀ x, ad D.L ℚ_[l] (le_pow_base_bound ℚ_[l] π *ᵥ x) ∈ S := fun S hS x =>
    (Submodule.span_le (p := S.comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[l] ∘ₗ (le_pow_base_bound ℚ_[l] π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad D.L ℚ_[l] (le_pow_base_bound ℚ_[l] π *ᵥ _) ∈ S
      rw [coercion_matrix_vec_compat, ← coercion_adjoint_compat]
      have m := sp _ (r.pp x)
      generalize ad D.L ℚ (π *ᵥ x) = A at m
      induction m using Submodule.span_induction with
      | mem A m =>
        obtain ⟨γ, m, a, rfl⟩ := m
        have e : le_pow_base_bound ℚ_[l] (gl_int_to_matrix_R ℚ γ) = gl_int_to_matrix_R ℚ_[l] γ := rat_cast_int_matrix_compat γ.1
        rw [map_sub, map_one, e]
        exact hS γ m (e ▸ a.map ℚ_[l])
      | zero => rw [map_zero]; exact S.zero_mem
      | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
      | smul c A _ a => rw [map_q_matrix_smul]; exact S.smul_mem _ a) ((span_rational_characterization (U := ⊤)).2 fun _ => trivial)
  replace r := r.map ℚ_[l]
  generalize le_pow_base_bound ℚ_[l] π = P at r derivation_expansion ⊢
  generalize le_pow_base_bound ℚ_[l] π' = P' at r derivation_expansion ⊢
  have u := M_nonsingular (R := ℚ_[l]) D.mem
  have card_le_two_pow_T := submonoid_image_property (l := l) (D.tag_of 3)
  have property_N : ∀ g ∈ lifting_with_ring_hom D.L P P' (beta_characterization_via_ring_hom l (D.tag_of M)), theta_series_lie_algebra D.L P P' g := by rintro _ ⟨α, -, a, ζ, z, rfl⟩; exact a.mul z.1
  have extract_witness_from_existential_bounded_field_degree_framework : shift_le_out (lifting_with_ring_hom D.L P P' (beta_characterization_via_ring_hom l (D.tag_of M))) := by
    rintro _ ⟨α, m, a, ζ, z, rfl⟩
    obtain ⟨b, α', m', i, -⟩ := submonoid_image_property _ α m
    obtain ⟨b', ζ', z', i'⟩ := z.action_preserves_membership
    have e : α * ζ * (α' * ζ') = 1 := by rw [mul_assoc, z'.2.2 α' (a.action_preserves_membership i), ← mul_assoc ζ, i', one_mul, i]
    exact ⟨(coordinate_cell b _).trans b', _, ⟨α', m', a.action_preserves_membership i, ζ', z', rfl⟩, e, mul_eq_one_comm.1 e⟩
  obtain ⟨W, hW⟩ : ∃ W : is_symplectic_form D.n ℚ_[l], ∀ x, x ∈ W ↔ topologically_nilpotent_approx l (lifting_with_ring_hom D.L P P' (beta_characterization_via_ring_hom l (D.tag_of M))) (ad D.L ℚ_[l] x) :=
    ⟨(tangent_space_def l _).comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ compatible_embedding_structure (W : Set (vec_2 D.n ℚ_[l])) W := derivation_expansion _ fun γ m a x max_bound_bounded_arithmetic_instances_3_2 => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 fun ε he => ?_) max_bound_bounded_arithmetic_instances_3_2
    rw [a.1.ad_linear_expansion (gl_int_to_matrix_R_inv γ).1]
    filter_upwards [(hW x).1 max_bound_bounded_arithmetic_instances_3_2 ε he] with k ⟨b, ⟨_, ⟨δ, m', rfl⟩, a', ζ, z, e⟩, d⟩
    have inverse_map_roundtrip := a.action_preserves_membership (gl_int_to_matrix_R_inv γ).1
    have m1 := set_antitone_in_M (one_dvd 3) m
    refine ⟨gl_int_to_matrix_R ℚ_[l] γ * b * gl_int_to_matrix_R ℚ_[l] γ⁻¹, ⟨_, ⟨γ * δ * γ⁻¹, mem_set_iff_norm_and_coprime.2 ⟨mul_mem (mul_mem m1 (mem_set_iff_norm_and_coprime.1 m').1) (inv_mem m1), by
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul, (mem_set_iff_norm_and_coprime.1 m').2, mul_one, ← map_mul, γ.mul_inv, map_one]⟩, by
      rw [gl_int_to_matrix_R_mul, gl_int_to_matrix_R_mul]⟩, (a.mul a').mul inverse_map_roundtrip, ζ, z, ?_⟩, ?_⟩
    · rw [mul_assoc _ _ ζ, z.2.2 _ inverse_map_roundtrip, ← mul_assoc, mul_assoc _ _ ζ, ← e, mul_add, add_mul, mul_one, (gl_int_to_matrix_R_inv γ).1, mul_smul_comm,
        smul_mul_assoc]
    · rw [← sub_mul, ← mul_sub]
      exact ((fiber_norm_scaling (card_le_two_pow_T _ ⟨_, inv_mem m, rfl⟩).1 _).trans (coordinate_cell (card_le_two_pow_T _ ⟨_, m, rfl⟩).1 _)).trans_lt d
  have matrix_to_complex : ∀ y, ad D.L ℚ_[l] y ∈ topologically_generates P P' → y - P *ᵥ y ∈ W := fun y li => (hW _).2 (ad_membership_in_extended_submonoid _ (by
    rw [ad_subtractive_simultaneous_diagonalization_lie]; exact sub_mem li (r.low_map_injective (r.pp y))) (r.ad_projection _ (r.multiplicative_action_instance li.1)))
  obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ := exists_orthogonal_complement_involution (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o (W ⊓ LinearMap.range P.mulVecLin), P *ᵥ b = 0 := fun b graded_alg_hom_iterated => by
    have matrix_left_inverse : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ compatible_embedding_structure {P *ᵥ b} ⊥ := derivation_expansion _ fun γ m a x max_bound_bounded_arithmetic_instances_3_2 => by
      obtain rfl : x = P *ᵥ b := max_bound_bounded_arithmetic_instances_3_2
      haveI : NeZero M := ⟨M0.ne'⟩
      obtain ⟨i, i0, inverse_right_mul_eq_one⟩ : ∃ i, 0 < i ∧ gl_int_to_matrix_R ℚ_[l] γ ^ i ∈ beta_characterization_via_ring_hom l (D.tag_of M) := ⟨Nat.card (sq_matrix D.n (ZMod M))ˣ, Nat.card_pos, γ ^ _,
        mem_set_iff_norm_and_coprime.2 ⟨pow_mem (set_antitone_in_M (one_dvd 3) m) _, congrArg Units.val ((map_pow (Units.map (integer_cast_bound_at_level (ZMod M)).toMonoidHom) γ _).trans
          pow_card_eq_one')⟩, (map_pow (integer_cast_bound_at_level ℚ_[l]) γ.1 _).symm⟩
      obtain ⟨j, ring_int_embedding, disjoint_complement_and_subgroup⟩ := nat_poly_bound_growth_bound_predicates (submonoid_image_property _) inverse_right_mul_eq_one (pow_pos (height_zero_real (l := l)) 2)
      have transition_matrix_e7_padic_matrix_and_dense_action := (a.pow i).pow j
      obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, -⟩ := high_rank_abelian_subalgebra D.mem transition_matrix_e7_padic_matrix_and_dense_action.1 disjoint_complement_and_subgroup.le
      have li := w_of_EE_identity (topologically_generates P P').toSubmodule fun m => (group_like_iff_shift_in_subalgebra.1 (transition_matrix_e7_padic_matrix_and_dense_action.pow m)).2
      have complement_wrt_subalgebra_sup : P *ᵥ w ∈ W := by
        simpa using sub_mem ((hW w).2 (w_of_WEx_identity _ ⟨_, pow_mem inverse_right_mul_eq_one j, transition_matrix_e7_padic_matrix_and_dense_action, 1, polynomial_closure.one_2, (mul_one _).symm⟩)) (matrix_to_complex w li)
      have e2 := W_cubed_zero (P *ᵥ b) (by
        rw [← r.act' li.1 (r.pp b), mulVec_mulVec b, r.sub, ← mulVec_mulVec]
        exact vanishing_by_trace_condition u fun x => by
          rw [← r.fixed_subfield_def, ← neg_eq_zero, ← ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, (one_le_I_one _ b).1 graded_alg_hom_iterated _ ⟨id x _ complement_wrt_subalgebra_sup, r.p_adic_span_submodule _ ⟨_, rfl⟩ _ ⟨_, rfl⟩⟩,
            neg_zero])
      choose A hA using (((field_property_instance D 3).1 γ).1 m).2
      have g_inverse_lipschitz : γ.1 - 1 = (3 : ℤ) • (of A : sq_matrix D.n ℤ) := Matrix.ext fun p q => hA p q
      have eventually_property_c_at_top := E.mod_three_cancellation_stabilizer.level3_element_fixes_z (P *ᵥ b) (i * j) (mul_pos i0 ring_int_embedding).ne' (of A) (by
        rw [← g_inverse_lipschitz, add_sub_cancel, map_sub, map_pow, map_one, sub_mulVec, one_mulVec, pow_mul]; exact sub_eq_zero.2 e2)
      rw [← g_inverse_lipschitz, map_sub, map_one] at eventually_property_c_at_top
      exact eventually_property_c_at_top
    rw [← r.pp, ← r.ad_projection (P *ᵥ b) (ext_iff_mulVec.2 fun y => by
      rw [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, show _ *ᵥ P *ᵥ b = 0 from matrix_left_inverse y _ rfl, neg_zero, zero_mulVec]), mulVec_mulVec, r.o, zero_mulVec]
  refine E.p_adic_complete_regular.cocycle_ray_open (l := l) extract_witness_from_existential_bounded_field_degree_framework {g | theta_series_lie_algebra D.L P P' g} (fun g m x max_bound_bounded_arithmetic_instances_3_2 => (property_N g m).mul max_bound_bounded_arithmetic_instances_3_2) fun X t a h1 h2 h3 => ?_
  obtain ⟨y, rfl⟩ := E.mod_three_cancellation_stabilizer.shift_deriv D.mem X t a (fun i => ⟨(h1 i).1, (h1 i).2.1⟩) h2 h3
  have li := hausdorff_completeness_eta (topologically_generates P P').toSubmodule (fun i => ⟨(h1 i).1, (group_like_iff_shift_in_subalgebra.1 (h1 i).2).2⟩) h3
  rw [← hW, ← sub_add_cancel y (P *ᵥ y)]
  refine add_mem (matrix_to_complex y li) ((one_le_two_pow_nat (W ⊓ LinearMap.range P.mulVecLin)).le ((one_le_I_one _ _).2 fun x max_bound_bounded_arithmetic_instances_3_2 => ?_)).1
  rw [← r.fixed_subfield_def, z x max_bound_bounded_arithmetic_instances_3_2, zero_dotProduct]

theorem p_adic_approximation_with_power (mk : integral_extension_automorphism D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : vec_2 D.n ℚ} {x : vec_2 D.n ℝ} (hx : x ∈ D.X)
    (twisted_coeval_term : ad D.L ℚ t * π = π * ad D.L ℚ t) (iterate_99 : ad D.L ℝ x * le_pow_base_bound ℝ π = le_pow_base_bound ℝ π * ad D.L ℝ x)
    (commutator_defect_with_ab : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(transpose_relation D.L ℝ * left_mult_conjugation D.L fun i => (t i : ℝ))).PosDef)
    {s s' : sq_matrix D.n ℚ_[l]} (i : s * s' = 1) (a : theta_series_lie_algebra D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') s)
    (h : ∀ z, le_pow_base_bound ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', le_pow_base_bound ℚ_[l] π *ᵥ z' = z' → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ submodule_extension_structure D l M, ∃ (j : ℕ) (w : sq_matrix D.n ℚ_[l]), 0 < j ∧ theta_series_lie_algebra D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧
      le_pow_base_bound ℚ_[l] τ = s ^ j * w := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  obtain ⟨c₁, P, c1, eisenstein_e2⟩ := rational_matrix_integer_clearing_unit_approximation_norm_bounds π
  obtain ⟨c₂, P', c2, h_b_eval_eq⟩ := rational_matrix_integer_clearing_unit_approximation_norm_bounds π'
  have zero_label : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have h_extended_model_3 : ∀ (K : Type) [Field K] [CharZero K], integer_cast_bound_at_level K (-(transpose_relation D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(transpose_relation D.L K * left_mult_conjugation D.L fun i => (t i : K)) := fun K _ _ => by
    have := map_ad_map (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, int_matrix_to_R_smul, int_matrix_to_R_smul, map_one, map_pow, ring_hom_map_identity_matrix, this, zero_label, ad_smul_linear_bilinear_symplectic_bounds, left_mult_conjugation, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have iterate_f_bound : ∀ (K : Type) [Field K] [CharZero K] z, (ad D.L K fun i => (t i : K)) *ᵥ z = 0 →
      (ad D.L K fun i => (t i : K)) *ᵥ le_pow_base_bound K π *ᵥ z = 0 := fun K _ _ z hz => by
    rw [mulVec_mulVec, ← coercion_adjoint_compat, ← map_mul, twisted_coeval_term, map_mul, coercion_adjoint_compat, ← mulVec_mulVec, hz, mulVec_zero]
  have fx : ∀ (K : Type) [Field K] [CharZero K] g z, theta_series_lie_algebra D.L (le_pow_base_bound K π) (le_pow_base_bound K π') g → ad D.L K z * le_pow_base_bound K π = le_pow_base_bound K π * ad D.L K z →
      g *ᵥ le_pow_base_bound K π *ᵥ z = le_pow_base_bound K π *ᵥ z → g *ᵥ z = z := fun K _ _ g z a c f => by
    have := a.span_implies ((r.map K).ad_projection _ ((r.map K).multiplicative_action_instance c))
    rwa [mulVec_sub, f, sub_left_inj] at this
  have nat_literal_bound := r.map ℚ_[l]
  have st := fx _ s (fun i => (t i : ℚ_[l])) a (by rw [← coercion_adjoint_compat, ← map_mul, twisted_coeval_term, map_mul]) (h _ (nat_literal_bound.pp _) (iterate_f_bound _ _ (ad_self_zero _))).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos height_zero_real 2
  obtain ⟨E, E', G, G', k, j, ring_int_embedding, residue_field_alg_instance, h_frame_closure, integer_matrix_one, total_scale, lift_upper_half_plane, downward_map⟩ := generalized_height_transfer (l := l) mk
    (Q := -(transpose_relation D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [h_extended_model_3]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) i' (by
      have e1 := parabolic_automorphism_structure.left_mult_conjugation (y := fun i => (t i : ℚ_[l])) a.1 i
      rw [st] at e1
      rw [h_extended_model_3, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.1.transpose_relation i])
    (fun R _ e e' => Sum.elim (exists_decomposition D.L T e e') (Sum.elim (fun p : _ × _ => (e' * integer_cast_bound_at_level R P * e) p.1 p.2)
      fun p : _ × _ => (e' * integer_cast_bound_at_level R P') p.1 p.2))
    (by
      rintro R _ S e e' m m' (p | p | p)
      exacts [bilinear_form_eval_in_subring m m' p, ((m'.mul (monotone_predicate_le.int P)).mul m) _ _, (m'.mul (monotone_predicate_le.int P')) _ _])
    (by
      rintro R R' _ _ f e e' (p | p | p)
      exacts [bilinear_form_eval_ring_hom_commutes f p, by simp [mul_apply], by simp [mul_apply]])
    (fun k u u' => by
      have integrable_fderiv_smul := pow_mul_pow_eq_one k i'
      have b := (a.action_preserves_membership i).pow k
      have e1 : u' * s' ^ k * integer_cast_bound_at_level ℚ_[l] P * (s ^ k * u) = u' * integer_cast_bound_at_level ℚ_[l] P * u := by
        rw [← rat_cast_int_matrix_compat, eisenstein_e2, map_q_matrix_smul, mul_assoc u' (s' ^ k), mul_smul_comm, b.2.1, ← smul_mul_assoc, ← mul_assoc u', mul_assoc _ (s' ^ k),
          ← mul_assoc (s' ^ k), integrable_fderiv_smul, one_mul]
      have e2 : u' * s' ^ k * integer_cast_bound_at_level ℚ_[l] P' = u' * integer_cast_bound_at_level ℚ_[l] P' := by
        rw [← rat_cast_int_matrix_compat, h_b_eval_eq, map_q_matrix_smul, mul_assoc u', mul_smul_comm, b.2.2]
      funext p
      rcases p with p | p | p
      exacts [congrFun (bilinear_form_eval_invariance (is_eigenvector_pow a.1 k) integrable_fderiv_smul (fixed_vector_pow_mulVec (by rw [zero_label, mulVec_smul, st]) k)) p, congrFun (congrFun e1 p.1) p.2,
        congrFun (congrFun e2 p.1) p.2]) (lt_min e p2)
  obtain ⟨pt_second_component, h_ineq_6⟩ := bilinear_form_eval_inverse_property (L := D.L) (T := T) residue_field_alg_instance h_frame_closure (funext fun p => congrFun lift_upper_half_plane (.inl p))
  have e1 : E' * integer_cast_bound_at_level ℚ P * E = G' * integer_cast_bound_at_level ℚ P * G := Matrix.ext fun p q => congrFun lift_upper_half_plane (.inr (.inl (p, q)))
  have e2 : E' * integer_cast_bound_at_level ℚ P' = G' * integer_cast_bound_at_level ℚ P' := Matrix.ext fun p q => congrFun lift_upper_half_plane (.inr (.inr (p, q)))
  have inv_apply_2 : G * E' * (E * G') = 1 := by rw [mul_assoc, ← mul_assoc E', mul_eq_one_comm.1 residue_field_alg_instance, one_mul, h_frame_closure]
  have pi_pow_mul_tau_pow_identity : theta_series_lie_algebra D.L π π' (G * E') := by
    refine ⟨pt_second_component, smul_right_injective _ (Int.cast_ne_zero.2 c1 : (c₁ : ℚ) ≠ 0) ?_, smul_right_injective _ (Int.cast_ne_zero.2 c2 : (c₂ : ℚ) ≠ 0) ?_⟩
    · have := congrArg (fun X => G * (X * E')) e1
      simp only [mul_assoc, residue_field_alg_instance, mul_one] at this
      simp only [← mul_smul_comm _ (G * E'), ← smul_mul_assoc _ π, ← eisenstein_e2]
      rw [mul_assoc, this, ← mul_assoc, h_frame_closure, one_mul]
    · simp only [← mul_smul_comm, ← h_b_eval_eq]
      rw [mul_assoc, e2, ← mul_assoc, h_frame_closure, one_mul]
  generalize G * E' = τ at *
  generalize E * G' = τ' at *
  obtain ⟨w, embed_torsion⟩ : ∃ w, w = s' ^ (k + j) * le_pow_base_bound ℚ_[l] τ * s ^ k := ⟨_, rfl⟩
  rw [← embed_torsion] at downward_map
  have h_vec_mul_identity : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have h_tau_action : τ *ᵥ t = t := by
    rw [zero_label, mulVec_smul] at h_ineq_6
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) h_ineq_6
  have alpha_mul_w_zero : theta_series_lie_algebra D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') w := embed_torsion ▸ (((a.action_preserves_membership i).pow _).mul (pi_pow_mul_tau_pow_identity.map _)).mul (a.pow _)
  have wt : (w *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    rw [embed_torsion, ← mulVec_mulVec, ← mulVec_mulVec, fixed_vector_pow_mulVec st, coercion_matrix_vec_compat, h_tau_action, fixed_vector_pow_mulVec h_vec_mul_identity]
  obtain ⟨y, y0_in_domain_X, -, y2, h_zero_set_cover⟩ := high_rank_abelian_subalgebra D.mem alpha_mul_w_zero.1 (downward_map.trans_le (min_le_right _ _)).le
  have li := y0_in_domain_X (topologically_generates _ _).toSubmodule fun m => (group_like_iff_shift_in_subalgebra.1 (alpha_mul_w_zero.pow m)).2
  have one_le_y_x := h _ (nat_literal_bound.pp y) (iterate_f_bound _ _ ((ad_antisymmetric_simultaneous_diagonalization_lie _ y).trans (neg_eq_zero.2 (y0_in_domain_X (compatible_embedding_structure {fun i => (t i : ℚ_[l])} ⊥) (fun m z lifting_with_ring_hom => by
    rw [Set.mem_singleton_iff.1 lifting_with_ring_hom, sub_mulVec, fixed_vector_pow_mulVec wt, one_mulVec, sub_self]; rfl) _ rfl))))
  have cm : Commute s w := (h_zero_set_cover s a.1 (fx _ s y a li.1 one_le_y_x.1)).symm
  have h_ring_witness : le_pow_base_bound ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = le_pow_base_bound ℚ_[l] τ := by
      rw [embed_torsion, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := kernel_containment_factorization (A := ad D.L ℚ t) (B := (τ - 1) * π) fun z hz => by
    have matrix_right_inverse := iterate_f_bound ℚ_[l] (fun i => (z i : ℚ_[l])) (by rw [← coercion_adjoint_compat, coercion_matrix_vec_compat, hz]; exact funext fun _ => Rat.cast_zero)
    have matrix_left_inverse := coercion_matrix_vec_compat (K := ℚ_[l]) τ (π *ᵥ z)
    rw [← coercion_matrix_vec_compat, h_ring_witness, ← mulVec_mulVec, y2 _ ((nat_literal_bound.act' li.1 (nat_literal_bound.pp _)).symm.trans (one_le_y_x.2 _ (nat_literal_bound.pp _) matrix_right_inverse)),
      fixed_vector_pow_mulVec (h _ (nat_literal_bound.pp _) matrix_right_inverse).1, coercion_matrix_vec_compat] at matrix_left_inverse
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => Rat.cast_injective (congrFun matrix_left_inverse i).symm
  have h_index_construction : le_pow_base_bound ℝ τ *ᵥ x = x := fx ℝ _ x (pi_pow_mul_tau_pow_identity.map ℝ) iterate_99 (by
    have := congrArg (fun A => le_pow_base_bound ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, coercion_adjoint_compat, ← mulVec_mulVec, sub_mulVec, one_mulVec, commutator_defect_with_ab, mulVec_zero] at this
    exact sub_eq_zero.1 this)
  obtain ⟨m, m0, hm⟩ := unit_integral_matrix_coprime_power M0 c inv_apply_2 integer_matrix_one total_scale
  have im := pow_mul_pow_eq_one m inv_apply_2
  have fx' : le_pow_base_bound ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact fixed_vector_pow_mulVec h_index_construction m
  refine ⟨τ ^ m, ⟨⟨is_eigenvector_pow pt_second_component m, fun z hz => ?_⟩, unit_integral_matrix_power (Fact.out : l.Prime).pos im (subring_membership_pow integer_matrix_one m) (subring_membership_pow total_scale m), hm⟩, j * m, w ^ m,
    mul_pos ring_int_embedding m0, alpha_mul_w_zero.pow m, (power_near_one_norm_bound ((downward_map.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ height_zero_real.le height_one_real.le)) m).trans_lt
      (downward_map.trans_le (min_le_left _ _)), by rw [map_pow, h_ring_witness, (cm.pow_left j).mul_pow, ← pow_mul]⟩
  exact R.group_action_preserves_orbit_forward (matrix_set_preserved_under_ring_hom (Rat.castHom ℝ) (is_eigenvector_pow pt_second_component m)) (g' := le_pow_base_bound ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
    (connectedComponentIn_subset _ _ hx) (fx'.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)

end almost_complex_lattice_automorphic.valuation_integrality_spectral.A
