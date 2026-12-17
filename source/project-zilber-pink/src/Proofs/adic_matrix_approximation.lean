import Proofs.valuation_fixed_point_prime

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.X
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius NumberField
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate map_int_to_rat le_pow_base_bound)
variable {n N : ℕ} {L : structure_alt_jac n} {A : Type} [CommRing A]

theorem index_type_constructor {G : Set (sq_matrix n A)} {c t : A} {u u' Δ Δ' π : sq_matrix n A} (hc : ∀ W, (∀ g ∈ G, Commute W g) → ∀ x, Commute W (c • ad L A x))
    (i : u * u' = 1) (a : parabolic_automorphism_structure L u) (j : Δ * Δ' = t ^ 2 • 1) (j' : Δ' * Δ = t ^ 2 • 1) (b : ∀ x, t • (Δ' * ad L A x) = ad L A (Δ' *ᵥ x) * Δ')
    (p1 : ∀ v, Commute π (ad L A v)) (p2 : Commute π u) (two_pow_le_ack_three : Commute π Δ')
    (h : ∀ g ∈ G, Commute π g ∧ ∃ d d', d * π = g * π ∧ d' * Δ = Δ * d ∧ u * d * π = d' * u * π) :
    ((transpose_relation L A).det * c * t ^ 5) • ((t • u - Δ) * π) = 0 := by
  have q := (two_pow_le_ack_three.mul_right p2).eq
  have s : Δ' * u * π * u' * Δ = t ^ 2 • π := by rw [← q, mul_assoc π, mul_assoc Δ', i, mul_one, mul_assoc, j', mul_smul_comm, mul_one]
  have k := hc (t ^ 2 • (Δ' * u * π)) fun g m => by
    obtain ⟨c, d, d', e1, e2, g_inverse_lipschitz⟩ := h g m
    change _ = _
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul]; module))
      t ^ 2 • (Δ' * u * c.eq) - t ^ 2 • (Δ' * u * e1) + t ^ 2 • (Δ' * g_inverse_lipschitz) - Δ' * d' * j * u * π + Δ' * e2 * Δ' * u * π +
        j' * d * Δ' * u * π - t ^ 2 • (d * q) + t ^ 2 • (e1 * Δ' * u) + t ^ 2 • (g * q)
  have : (transpose_relation L A).det • (c * t ^ 4) • (π * (Δ' * u - t • 1)) = 0 := mulVec_injective (funext fun x => by
    have : ad L A ((c * t ^ 4) • π *ᵥ (Δ' *ᵥ u *ᵥ x - t • x)) = 0 := by
      rw [ad_smul_linear_bilinear_symplectic_bounds, show ∀ v, ad L A (π *ᵥ v) = ad L A v * π from fun v => mulVec_injective (funext fun z => by
        rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← (p1 _).eq, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie z, mulVec_neg, neg_neg, mulVec_mulVec, (p1 _).eq]), ad_subtractive_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds]
      linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul]; module))
        t • ((k x).eq * u' * Δ) - (c * t ^ 2) • (ad L A (Δ' *ᵥ u *ᵥ x) * s) - (c * t ^ 2) • (b (u *ᵥ x) * u * π * u' * Δ) -
          (c * t ^ 3) • (Δ' * a x * π * u' * Δ) - (c * t ^ 3) • (Δ' * u * (p1 x).eq * u' * Δ) + (c * t ^ 3) • (ad L A x * s)
    have := congrArg ((transpose_relation L A).adjugate *ᵥ ·) (dotProduct_eq_zero _ fun y => (dotProduct_comm _ y).trans ((ad_trace_bilinear_form y _).trans
      (by rw [this, mul_zero, trace_zero])))
    simp only [mulVec_mulVec _ _ (transpose_relation L A), adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
    simpa only [smul_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec] using this)
  linear_combination (norm := (simp only [mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_zero]; module))
    Δ * this - ((transpose_relation L A).det * c * t ^ 4) • (Δ * q + j * u * π)
variable (A) in
abbrev one_point_measure_def : sq_matrix n ℤ →+* sq_matrix n A := (Int.castRingHom A).mapMatrix
theorem norm_injective : Function.Injective (one_point_measure_def ℚ : sq_matrix n ℤ → _) := map_injective Int.cast_injective
theorem matrix_hom_well_defined_mod_N (z : (N : A) = 0) {B B' : sq_matrix n ℤ} (h : congruent_mod_n N B B') : one_point_measure_def A B = one_point_measure_def A B' := Matrix.ext fun i j => sub_eq_zero.1 (by
  obtain ⟨s, e⟩ := h i j
  simpa [z] using congrArg (Int.cast : ℤ → A) e)
theorem ext_galois_basis {B : sq_matrix n ℤ} {t : ℕ} (h : ∀ x, one_point_measure_def A (t • (B * ad L ℤ x)) = one_point_measure_def A (ad L ℤ (B *ᵥ x) * B)) (x) :
    (t : A) • (one_point_measure_def A B * ad L A x) = ad L A (one_point_measure_def A B *ᵥ x) * one_point_measure_def A B := by
  rw [pi_eq_sum_univ' x]
  simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum,
    smul_comm (t : A)]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have := h (Pi.single i 1)
  rw [map_nsmul, map_mul, map_mul, ← Nat.cast_smul_eq_nsmul A] at this
  rwa [show Pi.single i 1 = Int.castRingHom A ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply], RingHom.mapMatrix_apply,
    map_submodule_by_linear, good_filter, good_filter]
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem unit_property_mod_N {u u'} (w : transfer_structure_congruence.unit_congruence_pair D u u') (p : 0 < N) (z : (N : A) = 0) : parabolic_automorphism_structure D.L (one_point_measure_def A (u N)) ∧ one_point_measure_def A (u N) * one_point_measure_def A (u' N) = 1 :=
  ⟨fun x => by simpa using ext_galois_basis (t := 1) (fun x => by simpa using matrix_hom_well_defined_mod_N z (w.commutator_x N p x).1) x,
    by rw [← map_mul, matrix_hom_well_defined_mod_N z (w.inv N p).2, map_one]⟩
theorem proj (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ (N : ℕ) (ι : Type) (_ : Fintype ι) (β : ι → ℂ) (z : ι → sq_matrix D.n ℤ), 0 < N ∧
    (∀ k, IsIntegral ℤ (β k) ∧ ∀ x, z k * ad D.L ℤ x = ad D.L ℤ x * z k) ∧ ∀ π, π = ∑ k, β k • one_point_measure_def ℂ (z k) →
    (∀ g g', g * g' = 1 → D.Hom D g → Commute π (le_pow_base_bound g)) ∧ (∀ y ∈ D.X, D.embed_right_real y * π = 0) ∧ ∀ x, (∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0) → π *ᵥ x = N • x := by
  obtain ⟨e, h, al, submonoid_element_is_nonsingular, -⟩ := term_soudpy D
  obtain ⟨K, N, _, triangular_action_conditions, k⟩ := den (x := fun i : _ × _ => (e i.1 i.2 : ℂ)) fun i => mem_algebraicClosure_iff.2
    ((al _ _).algHom Complex.ofRealHom.toRatAlgHom)
  haveI : NumberField K := {}
  let ι := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have inj : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨P, hP⟩ : ∃ P : sq_matrix D.n (𝓞 K), ι.mapMatrix P = Complex.ofRealHom.mapMatrix (N • (1 - e)) := ⟨N • 1 - of fun i j => ⟨⟨_, mul_mem
    (natCast_mem K N) (k (i, j)).1⟩, (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom Subtype.val_injective).1 (k (i, j)).2⟩, by
      rw [smul_sub, map_sub, map_sub, map_nsmul, map_nsmul, map_nsmul, map_one, map_one]
      exact congrArg _ (Matrix.ext fun i j => (nsmul_eq_mul _ _).symm)⟩
  have c : ∀ g, g * e = e * g → Commute (ι.mapMatrix P) (Complex.ofRealHom.mapMatrix g) := fun g q =>
    hP ▸ (((Commute.one_left g).sub_left q.symm).smul_left N).map _
  let b := RingOfIntegers.basis K
  refine ⟨N, _, inferInstance, fun k => ι (b k), fun k => P.map (b.coord k), triangular_action_conditions, fun k => ⟨map_isIntegral_int ι (RingOfIntegers.isIntegral _),
    fun x => Matrix.ext fun i j => ?_⟩, fun π q => ?_⟩
  · have := (c _ (galois_descent_framework.adjoint_action_invariant_subspace.e_is h (Int.castRingHom ℝ ∘ x))).eq
    rw [good_filter, show Complex.ofRealHom.mapMatrix _ = ι.mapMatrix (one_point_measure_def _ (ad D.L ℤ x)) from Matrix.ext fun _ _ => by simp, ← map_mul, ← map_mul] at this
    have := congrArg (b.coord k) (inj (eval_grid_pair this i j))
    simpa only [mul_apply, map_sum, RingHom.mapMatrix_apply, map_apply, eq_intCast, mul_comm (P _ _), ← zsmul_eq_mul, map_zsmul, smul_eq_mul,
      mul_comm (b.coord k _)] using this
  obtain rfl : π = ι.mapMatrix P := q.trans (Matrix.ext fun i j => by
    simpa [Matrix.sum_apply, mul_comm, -Module.Basis.sum_repr] using congrArg ι (b.sum_repr (P i j)))
  refine ⟨fun g g' i a => ?_, fun y m => ?_, fun x m => ?_⟩
  · exact c (map_to_real_x g) (submonoid_element_is_nonsingular _ ⟨⟨isUnit_det_of_right_inverse ((rat_det_mul g g').symm.trans ((congrArg map_to_real_x i).trans coe_matrix_one)),
      dense_subfield_structure_def.invertible_map (Rat.castHom ℝ) a.1⟩, a.2⟩)
  · rw [hP, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real]
    refine (map_mul Complex.ofRealHom.mapMatrix _ _).symm.trans ?_
    rw [mul_smul_comm, show _ * (1 - e) = 0 from mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, (h.2 v).2 y m, zero_mulVec]), smul_zero, map_zero]
  have l : ∀ (l : ℂ →ₗ[ℝ] ℝ) (B : sq_matrix D.n ℝ) i, l ((B.map Complex.ofReal *ᵥ x) i) = (B *ᵥ (l ∘ x)) i := fun l B i => by
    simp only [mulVec, dotProduct, map_sum, map_apply, ← Complex.real_smul, map_smul, smul_eq_mul, Function.comp_apply]
  have : ∀ l : ℂ →ₗ[ℝ] ℝ, e *ᵥ (l ∘ x) = 0 := fun f => galois_descent_framework.adjoint_action_invariant_subspace.val h (zero_mem _) fun y a => funext fun i => by
    rw [sub_zero, ← l, ← ad_complex_lifts_real, show ad D.L ℂ (unit_conjugate y) *ᵥ x = 0 from m y a]; exact map_zero f
  rw [hP, map_nsmul, map_sub, map_one, smul_mulVec, sub_mulVec, one_mulVec, show Complex.ofRealHom.mapMatrix e *ᵥ x = 0 from funext fun i => Complex.ext
    ((l Complex.reLm e i).trans (congrFun (this _) i)) ((l Complex.imLm e i).trans (congrFun (this _) i)), sub_zero]

theorem main_result_adic_matrix_approximation (opaque_theorem_with_five_hypotheses : ad_image_span_condition) (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) : p_adic_approximation_property_valuation_frobenius_approximation := by
  intro D M e M0 block_matrix_type e0 sc_inv_lam_pow_c
  have lv := fun N => (field_property_instance D N).1
  let G := (fun γ : gl_int D.n => γ.1 ^ e) '' D.tag_of M
  choose c hc using fun i => multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ (Submonoid.closure (one_point_measure_def ℚ '' G))
    (ad D.L ℚ (Pi.single i 1)) ((Algebra.adjoin_eq_span ℚ (one_point_measure_def ℚ '' G)).le ((Submodule.span_le (p := (Algebra.adjoin ℚ (one_point_measure_def ℚ '' G)).toSubmodule)).2 (by
      rintro _ ⟨γ, m, rfl⟩
      exact Algebra.adjoin_mono (t := one_point_measure_def ℚ '' G) (Set.singleton_subset_iff.2 ⟨_, ⟨γ, m, rfl⟩, map_pow _ _ _⟩) (galois_descent_framework.nonintegral_valuation.pow _ γ e e0 fun i j =>
        (Int.natCast_dvd_natCast.2 block_matrix_type).trans (((lv M γ).1 m).2 i j))) (opaque_theorem_with_five_hypotheses D M M0 block_matrix_type sc_inv_lam_pow_c _)))
  replace hc : ∀ (A : Type) [CommRing A] W, (∀ g ∈ one_point_measure_def A '' G, Commute W g) → ∀ x, Commute W ((((∏ i, c i).1 : ℤ) : A) • ad D.L A x) := fun A _ W h x => by
    rw [ad, Finset.smul_sum]
    refine .sum_right _ _ _ fun i _ => ?_
    obtain ⟨B, m, q⟩ := (Submodule.span_le (p := ((Subring.closure G).map (one_point_measure_def ℚ)).toAddSubgroup.toIntSubmodule)).2
      ((Submonoid.closure_le (S := ((Subring.closure G).map (one_point_measure_def ℚ)).toSubmonoid)).2 (Set.image_mono Subring.subset_closure)) (hc i)
    obtain rfl : B = (c i).1 • D.L.c i := norm_injective (q.trans (by rw [map_zsmul]; exact congrArg (fun B : sq_matrix D.n ℚ => (c i).1 • B) (show ad _ _ _ = one_point_measure_def ℚ _ by simp [ad, Pi.single_apply])))
    have : Commute W _ := (Subring.closure_le (t := (Subring.centralizer {W}).comap (one_point_measure_def A))).2 (fun g m _ r => r ▸ h _ ⟨g, m, rfl⟩) m W rfl
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), smul_comm, Submonoid.coe_mul, Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul A (c i)]
    rw [map_zsmul] at this
    exact (this.smul_right _).smul_right _
  have c0 := nonZeroDivisors.coe_ne_zero (∏ i, c i)
  generalize (∏ i, c i).1 = c at hc c0
  have κ : ∀ (A : Type) [CommRing A], (transpose_relation D.L A).det = ((transpose_relation D.L ℤ).det : ℤ) := fun A _ => ((Int.castRingHom A).map_det (transpose_relation D.L ℤ)).symm
  replace c0 : (transpose_relation D.L ℤ).det * c ≠ 0 := mul_ne_zero (fun z => M_nonsingular (R := ℚ) D.mem (by simp [κ ℚ, z])) c0
  refine ⟨_, Int.natAbs_pos.2 c0, fun p v a N₁ i δ u u' hp e1 ⟨t0, _, β, hβ, b, b', bounded_of_succ⟩ _ _ w cast_vec_int_to_rat => ?_⟩
  obtain ⟨Δ, d1⟩ : ∃ Δ, one_point_measure_def ℚ Δ = p ^ i • δ := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (bounded_of_succ a b).1).trans (nsmul_eq_mul _ _).symm⟩
  obtain ⟨Δ', d2⟩ : ∃ Δ, one_point_measure_def ℚ Δ = p ^ i • β := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (bounded_of_succ b a).2).trans (nsmul_eq_mul _ _).symm⟩
  have k : ∀ (A : Type) [CommRing A] (N : ℕ) (π : sq_matrix D.n A), 0 < N → (N : A) = 0 → (∀ v, Commute π (ad D.L A v)) → Commute π (one_point_measure_def A (u N)) →
      Commute π (one_point_measure_def A Δ') → (∀ γ ∈ D.tag_of M, Commute π (one_point_measure_def A γ.1) ∧ ∃ d d' : gl_int D.n, one_point_measure_def A ((d⁻¹ * γ ^ e).1 - 1) * π = 0 ∧ int_vec_to_rat d' * δ = δ * int_vec_to_rat d ∧
        one_point_measure_def A (u N * d.1 - d'.1 * u N) * π = 0) → one_point_measure_def A (((transpose_relation D.L ℤ).det * c * (p ^ i) ^ 5) • (p ^ i • u N - Δ)) * π = 0 := fun A _ N π triangular_action_conditions z p1 p2 two_pow_le_ack_three h => by
    have j : ∀ {Δ Δ' δ β}, one_point_measure_def ℚ Δ = p ^ i • δ → one_point_measure_def ℚ Δ' = p ^ i • β → δ * β = (1 : sq_matrix D.n ℚ) → one_point_measure_def A Δ * one_point_measure_def A Δ' = ((p ^ i : ℕ) : A) ^ 2 • 1 :=
      fun {Δ Δ' _ _} a b c => by
        rw [← map_mul, show Δ * Δ' = (p ^ i) ^ 2 • 1 from norm_injective (by rw [map_mul, a, b, smul_mul_smul_comm, c, map_nsmul, map_one, sq]),
          map_nsmul, map_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    have := index_type_constructor (hc A) (unit_property_mod_N w triangular_action_conditions z).2 (unit_property_mod_N w triangular_action_conditions z).1 (j d1 d2 b') (j d2 d1 b) (ext_galois_basis fun x => congrArg _ (norm_injective (by
      rw [map_nsmul, map_mul, map_mul, RingHom.mapMatrix_apply _ (ad _ _ _), RingHom.mapMatrix_apply _ (ad _ _ _), ← good_filter, ← good_filter, ← map_submodule_by_linear,
        ← RingHom.mapMatrix_apply, d2, smul_mul_assoc, hβ.1, smul_mulVec, ad_eq_linear_map (_ • _), map_nsmul, smul_mul_smul_comm, smul_smul]; rfl)))
      p1 p2 two_pow_le_ack_three (by
        rintro _ ⟨_, ⟨γ, m, rfl⟩, rfl⟩
        obtain ⟨c, d, d', e1, e2, g_inverse_lipschitz⟩ := h γ m
        refine ⟨map_pow (one_point_measure_def A) _ _ ▸ c.pow_right e, one_point_measure_def A d.1, one_point_measure_def A d'.1, ?_, ?_, by rwa [map_sub, map_mul, map_mul, sub_mul, sub_eq_zero] at g_inverse_lipschitz⟩
        · have := congrArg (one_point_measure_def A d.1 * ·) e1
          simp only [← mul_assoc, ← map_mul, mul_sub, Units.val_mul, Units.mul_inv, one_mul, mul_one, mul_zero] at this
          rwa [map_sub, sub_mul, sub_eq_zero, eq_comm] at this
        · rw [← map_mul, ← map_mul, show d'.1 * Δ = Δ * d.1 from norm_injective (by
            rw [map_mul, map_mul, d1, mul_smul_comm, smul_mul_assoc]; exact congrArg _ e2)])
    rw [map_zsmul, map_sub, map_nsmul, smul_mul_assoc, ← Int.cast_smul_eq_zsmul A, ← Nat.cast_smul_eq_nsmul A, ← this, κ A]
    congr 1; simp
  refine ⟨fun N triangular_action_conditions h => ?_, fun h j x x1 c0_prime_bound l => ?_⟩
  · have n1 : N₁ ≠ 0 := fun z => c0 (by simpa [z] using e1)
    have n0 := mul_pos triangular_action_conditions (Nat.pos_of_ne_zero n1)
    obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.one_lt.ne'
    have z : ((N * N₁ : ℕ) : ZMod N') = 0 := by simp [r]
    have := k _ _ 1 n0 z (fun _ => .one_left _) (.one_left _) (.one_left _) fun γ m => ⟨.one_left _, by
      obtain ⟨d, d', e1, e2, ⟨k, Z, g_inverse_lipschitz⟩, -⟩ := h γ m
      refine ⟨d, d', by rw [map_sub, matrix_hom_well_defined_mod_N z ((lv _ _).1 e1.1).2, sub_self, zero_mul], e2, ?_⟩
      rw [pow_zero, mul_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at g_inverse_lipschitz
      have := congrArg (one_point_measure_def (ZMod N')) (norm_injective (a₁ := p ^ k • (u _ * d.1 - d'.1 * u _)) (a₂ := (N * N₁) • Z) (by
        rw [map_nsmul, map_nsmul, map_sub, map_mul, map_mul]; exact g_inverse_lipschitz))
      rwa [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N'), ← Nat.cast_smul_eq_nsmul (ZMod N'), z, zero_smul,
        ((ZMod.isUnit_iff_coprime _ _).2 ((hp.coprime_iff_not_dvd.2 q).pow_left k)).smul_eq_zero, ← mul_one (one_point_measure_def _ _)] at this⟩
    rw [mul_one] at this
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun x y => show (N : ℤ) ∣ p ^ s * p ^ a * (p ^ i) ^ 5 * (Δ x y - p ^ i * u N x y) by
      have t := mul_dvd_mul_left ((p : ℤ) ^ s) (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (eval_grid_pair this x y)).trans
        (mul_dvd_mul_right (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _) _))
      rw [← Nat.cast_pow, ← Nat.cast_mul, ← r, e1, Nat.cast_mul] at t
      refine (mul_dvd_mul_iff_right (Nat.cast_ne_zero.2 n1)).1 ?_
      convert ((mul_dvd_mul_right ((w.galois_equivariant_pair_implies_approx_sequence N _ n0 (dvd_mul_right _ _)).1 x y) N₁).mul_left (-(p ^ s * p ^ a * (p ^ i) ^ 6))).sub t using 1
      simp only [Matrix.sub_apply, Matrix.smul_apply]; simp; ring
    refine ⟨s + a + i * 6, of Z, Matrix.ext fun x y => ?_⟩
    have a1 := congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds x y)
    have a2 := eval_grid_pair d1 x y
    simp at a1 a2 ⊢
    rw [← a1, a2]; ring
  obtain ⟨N, ι, _, y, z, triangular_action_conditions, h1, h2⟩ := proj term_soudpy D
  obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero (Int.natAbs_ne_zero.2 c0) triangular_action_conditions.ne') p hp.one_lt.ne'
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = j + (s + i * 6) := ⟨_, rfl⟩
  let π : sq_matrix D.n v.V := ∑ k, (⟨_, dense_subfield_structure_def.integral_in_valuation_subring v.V (h1 k).1⟩ : v.V) • one_point_measure_def _ (z k)
  let f := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ J})
  have m : ∀ {A : Type} [CommRing A] (g : v.V →+* A), (∀ B, g.mapMatrix (one_point_measure_def _ B : sq_matrix D.n _) = one_point_measure_def A B) ∧
      g.mapMatrix π = ∑ k, g ⟨_, dense_subfield_structure_def.integral_in_valuation_subring v.V (h1 k).1⟩ • one_point_measure_def A (z k) := fun g =>
    ⟨fun B => Matrix.ext fun _ _ => by simp, Matrix.ext fun _ _ => by simp [π, Matrix.sum_apply]⟩
  obtain ⟨h2, h3, h4⟩ := h2 _ (m v.V.subtype).2
  have z0 : ((p ^ J : ℕ) : _ ⧸ Ideal.span {(p : v.V) ^ J}) = 0 := by
    rw [← map_natCast f, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have cm : ∀ B, Commute (v.V.subtype.mapMatrix π) (le_pow_base_bound (one_point_measure_def ℚ B)) → Commute (f.mapMatrix π) (one_point_measure_def _ B) := fun B c => (m f).1 B ▸ Commute.map
    (map_injective Subtype.val_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by
      rw [map_mul, map_mul, (m _).1]; convert c.eq <;> (ext; simp))) _
  have off : ∀ α β B, bounded_prime_predicate v D J α β → one_point_measure_def ℚ B = α - β → one_point_measure_def _ B * f.mapMatrix π = 0 := fun α β B o e => Matrix.ext fun a b => by
    obtain ⟨t, t1, t2⟩ := o ((v.V.subtype.mapMatrix π).col b) (fun a => (π a b).2) (fun y m => funext fun a => eval_grid_pair (h3 y m) a b) a
    rw [← (m f).1, ← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨⟨t, t1⟩, Subtype.ext ?_⟩)
    simpa [← e, mulVec, dotProduct, mul_apply] using t2
  have := k _ _ (f.mapMatrix π) (pow_pos hp.pos J) z0 (fun x => (m f).2 ▸ .sum_left _ _ _ fun k _ => (commute_int_cast_ad (h1 k).2 x).smul_left _)
    ((m f).2 ▸ .sum_left _ _ _ fun k _ => Commute.smul_left (show _ = _ by
      rw [← map_mul, ← map_mul, matrix_hom_well_defined_mod_N z0 (cast_vec_int_to_rat _ (h1 k).2 _ (pow_pos hp.pos J))]) _)
    (cm _ (by rw [d2, show le_pow_base_bound (p ^ i • β) = p ^ i • le_pow_base_bound β from map_nsmul (Rat.castHom ℂ).mapMatrix _ β]; exact (h2 _ _ b hβ).smul_right _)) fun γ a =>
      ⟨cm _ (h2 _ _ (gl_int_to_matrix_R_inv γ).1 ((field_property_instance D M).2 γ ((lv _ _).1 a).1).2.2), by
        obtain ⟨d, d', e1, e2, -, g_inverse_lipschitz⟩ := h J γ a
        rw [one_mul] at g_inverse_lipschitz
        exact ⟨d, d', off _ _ _ e1.2 (by rw [map_sub, map_one]; rfl), e2, off _ _ _ g_inverse_lipschitz (by rw [map_sub, map_mul, map_mul]; rfl)⟩⟩
  rw [← (m f).1, ← map_mul] at this
  choose t ht using fun a b => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (eval_grid_pair this a b))
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using (w.galois_equivariant_pair_implies_approx_sequence (p ^ j) _ (pow_pos hp.pos J) (pow_dvd_pow p (left_kernel_of_one_minus_eps ▸ le_self_add))).1
  have a1 := congrFun (congrArg (fun B => v.V.subtype.mapMatrix B *ᵥ x) (Matrix.ext ht : _ = (p : v.V) ^ J • of t)) l
  rw [map_mul, (m _).1, ← mulVec_mulVec, h4 x c0_prime_bound] at a1
  have a2 : ∀ b, (Δ l b : ℂ) = p ^ i * δ l b := fun b => by simpa using congrArg (Rat.cast : ℚ → ℂ) (eval_grid_pair d1 l b)
  have a3 : ∀ b, (u (p ^ j) l b : ℂ) = p ^ j * Z l b + u (p ^ J) l b := fun b => by
    simpa [sub_eq_iff_eq_add] using congrArg (Int.cast : ℤ → ℂ) (one_point_weighted_sum_probabilistic_independence_bounds l b)
  obtain ⟨ε, a_le_t_minus_invR_times_J_with_Q⟩ := Int.dvd_natAbs.2 (dvd_refl ((transpose_relation D.L ℤ).det * c))
  have ackermann_bound_by_A := congrArg (fun a : ℕ => ((a : ℤ) : ℂ)) r
  simp only [Nat.cast_mul, a_le_t_minus_invR_times_J_with_Q] at ackermann_bound_by_A
  have n0 : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun z => q (z ▸ dvd_zero p)
  refine ⟨∑ b, -(ε * (N' : ℂ)⁻¹ * t l b + Z l b) * x b, sum_mem fun b _ => mul_mem (neg_mem (add_mem (mul_mem (mul_mem (intCast_mem _ _)
    (cell_lifting_data.T.inv_mem' _ (nonunit_iff_valuation_lt_one hp v.lt q).not_lt)) (t l b).2) (intCast_mem _ _))) (x1 b), mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (s + i * 6)
      (Nat.cast_ne_zero.2 hp.ne_zero)) n0) ?_⟩
  rw [← sub_eq_zero, ← mul_zero (-ε : ℂ), ← sub_eq_zero.2 a1]
  simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp [a2, a3] at ackermann_bound_by_A ⊢
  rw [show (p : ℂ) ^ J = p ^ j * p ^ (s + i * 6) by rw [left_kernel_of_one_minus_eps, pow_add]]
  linear_combination (p ^ i) ^ 6 * (u (p ^ J) l b - δ l b) * x b * ackermann_bound_by_A + p ^ (s + i * 6) * p ^ j * ε * t l b * x b * mul_inv_cancel₀ n0

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.X
