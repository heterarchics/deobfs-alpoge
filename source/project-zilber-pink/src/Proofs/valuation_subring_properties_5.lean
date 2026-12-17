import Proofs.etale_ring_hom_coprime
import Proofs.derivation_kernel_subring
import Proofs.valuation_zariski_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_integral_extension
open NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism Box_g6_eval Subring almost_complex_lattice_automorphic.cell_lifting_data.T IsLocalRing

theorem main_technical_approximation {K : Type} [Field K] [NumberField K] (U : ValuationSubring K) (h : U ≠ ⊤) {x : K} (m : x ∈ U) :
    ∃ a s : 𝓞 K, (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ U ∧ x = a / s := by
  set f : 𝓞 K →+* U := (algebraMap _ K).codRestrict U.toSubring fun a => integral_element_in_valuation_subring_valuation_galois_descent (R := ℤ) a.2 U fun n => by simp
  have dvd_map : ∀ s, s ∉ (maximalIdeal U).comap f → (algebraMap _ K s)⁻¹ ∈ U := fun s hs => (U.valuation_le_one_iff _).mp (by
    rw [map_inv₀, show U.valuation (algebraMap _ K s) = 1 from (U.valuation_eq_one_iff (f s)).mp (of_not_not hs), inv_one])
  have ne : (maximalIdeal U).comap f ≠ ⊥ := fun e => h <| eq_top_iff.mpr fun x _ => by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    rw [div_eq_mul_inv]; exact mul_mem (f a).2 (dvd_map s fun m => nonZeroDivisors.ne_zero hs (e.le m))
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨_, inferInstance, ne⟩
  obtain ⟨a, s, hs, rfl⟩ := (ValuationSubring.eq_of_le_of_ne_top (P.valuationSubringAtPrime K)
    (by rintro x ⟨a, s, hs, rfl⟩; exact mul_mem (f a).2 (dvd_map s hs)) h).ge m
  exact ⟨a, s, fun e => hs (by rw [show s = 0 from Subtype.ext e]; exact zero_mem _), dvd_map s hs, (div_eq_mul_inv _ _).symm⟩
theorem pt_continuous_at_cd {O A : Type} (K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra K ℂ] (V : ValuationSubring ℂ) [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A] {g : O →+* ℂ}
    (j : Function.Injective g) (u : ∀ a, g a ∈ V) (w : ∀ a ∈ maximalIdeal O, V.valuation (g a) < 1) (i : Function.Injective (algebraMap O A))
    {I : Ideal A} (n : I ≠ ⊤) : ∃ x : A →+* ℂ, (∀ a ∈ I, x a = 0) ∨
      (∀ o, x (algebraMap O A o) = g o) ∧ ∀ a, x a ∈ V ∧ (a ∈ I → V.valuation (x a) < 1) := by
  obtain ⟨m, hm, l⟩ := I.exists_le_maximal n
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  by_cases c : algebraMap O A π ∈ m
  · let _ := g.toAlgebra
    have : FaithfulSMul O ℂ := (faithfulSMul_iff_algebraMap_injective ..).mpr j
    obtain ⟨x, -, hx⟩ := cell_lifting_data.T.lift V u w hπ m c ⊥ bot_le fun h => hπ.ne_zero (i (h.trans (map_zero _).symm))
    exact ⟨x, .inr ⟨x.commutes, fun a => ⟨(hx a).1, fun h => (hx a).2.2.2 (l h)⟩⟩⟩
  obtain ⟨x, h⟩ := zmod_to_one_point (O := O) K m fun o h => by_contra fun z => by
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible z hπ
    rw [map_mul, map_pow, Ideal.unit_mul_mem_iff_mem _ (u.isUnit.map _)] at h
    exact c (hm.isPrime.mem_of_pow_mem _ h)
  exact ⟨x, .inl fun a u => h a (l u)⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {y : vec_2 D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N : ℕ} {α : sq_matrix D.n ℚ} {i i' : Fin (C.r 3)} {H : frobenius_lift_framework.graded_structure s.N l}
theorem valuation_element_existence_derivation_integral_extension (o : W.growth_bound_structure O M i S) : ∃ h, ∃ m : h ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z ⊤ i), h ∈ W.OpSubgroupStructure M ∧ h ≠ 0 ∧ h⁻¹ ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (S ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤) ∧ S ≤ alpha_mul_w_zero _ h m := by
  obtain ⟨-, -, h, a, b, c, e⟩ := o
  obtain ⟨n, u⟩ := e 1 (one_mem _)
  exact ⟨h, integral_closure_monotone_of_subset (Z_O_i_monotone le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ u)), a, b,
    integral_closure_monotone_of_subset (sup_le_sup_left (integral_closure_monotone_integral_extension_automorphism le_top) _) c, fun x m => let ⟨n, u⟩ := e x m; ⟨_, integral_closure_monotone_of_subset (Z_O_i_monotone le_top) u⟩⟩
theorem filter_comap_inequality (h : ring_hom_agreement_on_vanishing_elements W.F O ≤ T) : ring_hom_agreement_on_vanishing_elements W.F O ≤ T.comap (W.π α : W.F →+* W.F) :=
  integral_closure_le_of_mem fun c m => h (((W.π α).commutes c).symm ▸ coeq_mem_span m :)
variable (A : W.main_axioms_valuation_subring_equivalence H N)
include A
theorem valuation_triple_compatibility (k : multiplier_structure D D d α) (o : W.growth_bound_structure O M i S) (o' : W.growth_bound_structure O' M' i' S') (n : W.ζ 1 i ≠ 0) (n' : W.ζ 1 i' ≠ 0) (f' : ∀ l, W.f i' l ∈ S')
    (hL : chain_threshold_structure L) (e : M ∣ L) (e' : M' * d ^ 2 ∣ L) (r : S ≤ T) (r' : W.pS α S' ≤ T) (v : T ≤ W.OpSubgroupStructure L)
    (w : T ≤ W.integral_closure_subring_valuation_subring_equivalence_2 (S ⊔ W.pS α S' ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤)) : W.growth_bound_structure ⊤ L i T := by
  obtain ⟨h, m, hl, h0, hi, ha⟩ := valuation_element_existence_derivation_integral_extension o
  obtain ⟨g, m', shifted_finsupp_construction, g_at_base, gi, ga⟩ := valuation_element_existence_derivation_integral_extension o'
  have z := A.zeta_alpha_nonzero k n'
  have omega_ne_zero_x := div_ne_zero z n
  have local_embedding := (A.val d α k i i').1
  have omega_inl_eq_eta := fixed_field_antitone ((mul_dvd_mul_right o'.1.2 _).trans e') (A.zeta_ratio_in_scaled_set k i i')
  have embed_to_r_vector : ∀ a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (S' ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤), W.π α a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (T ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤) := fun a => integral_closure_ring_hom_image (W.π α : W.F →+* W.F) fun _ t => subset_integral_closure
    (sup_le (map_le_iff_le_comap.1 (r'.trans le_sup_left)) (filter_comap_inequality le_sup_right) t)
  have h_substitution := embed_to_r_vector _ (integral_closure_monotone_of_subset (Z_O_i_le_S le_sup_right fun l => le_sup_left (a := S') (f' l)) (A.val d _ (inv_integral_extension_automorphism k) i' i).1)
  rw [(A.cocycle_property d α d _ k (inv_integral_extension_automorphism k)).1, left_inv_2 k, ← inv_div] at h_substitution
  have smul_zero_is_zero : ∀ a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z ⊤ i'), W.π α a ∈ alpha_mul_w_zero _ _ local_embedding := fun a u => integral_closure_le_adjoin_valuation_subring_equivalence local_embedding le_rfl (integral_closure_ring_hom_image (W.π α : W.F →+* W.F) (fun _ t => subset_integral_closure
    (Z_O_i_le_S (filter_comap_inequality ((le_sup_left.trans subset_integral_closure).trans (subring_le_integral_closure_integral_extension_automorphism local_embedding))) (fun l => ⟨1, by
      convert (A.val d α k i l).1 using 1
      rw [RingHom.coe_coe, A.pi_of_f_equals_zeta_ratio k]; field_simp⟩) t)) u)
  generalize W.ζ α i' / W.ζ 1 i = ω at *
  obtain ⟨t, gl_int_to_matrix_R⟩ := smul_zero_is_zero g m'
  have germ_at_zero : W.π α g ≠ 0 := (map_ne_zero _).2 g_at_base
  have parabolic_automorphism_structure := mul_mem m (mul_mem local_embedding gl_int_to_matrix_R)
  have inv_apply_2 : ∀ x, x ≠ 0 → ∀ b ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z ⊤ i), h * (ω * (ω ^ t * W.π α g)) = b * x → x⁻¹ ∈ alpha_mul_w_zero _ _ parabolic_automorphism_structure := fun x x0 b u q =>
    ⟨1, by rwa [pow_one, q, mul_inv_cancel_right₀ x0]⟩
  refine ⟨hL, v, _, mul_mem (fixed_field_antitone e hl) (mul_mem omega_inl_eq_eta (mul_mem (pow_mem omega_inl_eq_eta t) (fixed_field_antitone e' (A.pi_maps_into_scaled_set k shifted_finsupp_construction)))), by simp [*], ?_, fun a u => ?_⟩
  · rw [mul_inv, mul_inv, mul_inv, ← inv_pow, ← map_inv₀]
    exact mul_mem (integral_closure_monotone_of_subset (sup_le_sup_right r _) hi) (mul_mem h_substitution (mul_mem (pow_mem h_substitution t) (embed_to_r_vector _ gi)))
  obtain ⟨q, u⟩ := integral_closure_le_adjoin_valuation_subring_equivalence parabolic_automorphism_structure (sup_le (sup_le (ha.trans (localization_le_of_inverse_in m h0 (subring_le_integral_closure_integral_extension_automorphism parabolic_automorphism_structure) (inv_apply_2 h h0 _ (mul_mem local_embedding gl_int_to_matrix_R) (mul_comm _ _)))) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨q, u⟩ := ga u
    convert mul_mem (pow_mem (inv_apply_2 _ germ_at_zero _ (mul_mem m (mul_mem local_embedding (pow_mem local_embedding t))) (by ring)) q)
      (localization_le_of_inverse_in local_embedding omega_ne_zero_x (subring_le_integral_closure_integral_extension_automorphism parabolic_automorphism_structure) (inv_apply_2 ω omega_ne_zero_x _ (mul_mem m gl_int_to_matrix_R) (by ring)) (smul_zero_is_zero _ u)) using 1
    rw [map_mul, map_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ germ_at_zero), RingHom.coe_coe]))
    ((le_sup_left.trans subset_integral_closure).trans (subring_le_integral_closure_integral_extension_automorphism parabolic_automorphism_structure))) (w u)
  exact ⟨q, by rw [pow_succ', mul_assoc]; exact mul_mem parabolic_automorphism_structure u⟩
theorem theta_nonvanishing_condition (m : y ∈ D.X) (n : W.ζ 1 i ≠ 0) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 := fun e => by
  obtain ⟨j, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  exact (A.theta_ratio_membership m z i).spectrum_ncard (div_ne_zero n ((A.reg y m j).1 z).1) (by rw [arithmetic_data_bundle_integral_extension_automorphism.f, inv_div]; exact h j) (by rw [e, zero_div])
omit A

theorem valuation_nonvanishing_property_from_lifting (pt : embedding_existence_property) (co_exp_ad_eq_xi : period_axiom) : valuation_nonvanishing_property := fun D C s K W _ H N A p _ v P j d α Q G w k le hG F _ O z h_mem_s preirreducible_mem ⟨l₁, n₁⟩ => by
  have := Nonempty.intro l₁
  obtain ⟨l₀, max_bound_bounded_arithmetic_instances_3_2⟩ := Finite.exists_max fun l => O.valuation (z (G l))
  have n₀ : z (G l₀) ≠ 0 := fun e => n₁ (by simpa [e] using max_bound_bounded_arithmetic_instances_3_2 l₁)
  have i0 : ∀ l, O.valuation (z (G l) / z (G l₀)) ≤ 1 := fun l => by rw [map_div₀]; exact div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 l) zero_le
  suffices h : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, ¬ O.valuation (z (G l) / z (G l₀)) < 1 from h.imp fun T h => ⟨h.1, fun l m =>
    have e := (i0 l).eq_of_not_lt (h.2 l m)
    ⟨fun u => by simp [u] at e, fun l' => (O.valuation_le_one_iff _).1 (by
      rw [← div_div_div_cancel_right₀ n₀, map_div₀, e, div_one]; exact i0 l')⟩⟩
  obtain ⟨Q', z', hz⟩ := exists_extension_of_ring_hom_to_field z
  have mem : ∀ b c : Q, z c ≠ 0 → z b / z c ∈ O → b.1 / c.1 ∈ (O.toSubring.comap z').map Q'.subtype := fun b c n u =>
    let ⟨h, e⟩ := hz b c n; ⟨⟨_, h⟩, mem_comap.2 (e ▸ u), rfl⟩
  have := A.fin.1
  have : NumberField K := {}
  let q : K →+* algebraic_closure_Q_in_C := (algebraMap K ℂ).codRestrict algebraic_closure_Q_in_C fun a => mem_algebraicClosure_iff.2 (elements_of_K_are_algebraic A a.2)
  let κ := (algebraMap algebraic_closure_Q_in_C W.F).comp q
  have hκ : ∀ a : 𝓞 K, κ a = W.κ a := fun a => (A.fin.2.2.2 a _ rfl).symm
  let U := v.V.comap (algebraMap K ℂ)
  have iU : ∀ a : 𝓞 K, (a : K) ∈ U := fun a => integral_element_in_valuation_subring_valuation_galois_descent (R := ℤ) a.2 U fun n => by simp
  have base_u_squared : U ≠ ⊤ := fun e => (U.mem_nonunits_iff_or.mp ((valuation_comap_lt_one_iff_valuation_galois_descent v.V _ (p : K)).mpr (by simpa using v.lt))).elim
    (Nat.cast_ne_zero.mpr P.pr.1.ne_zero) (· (e.ge trivial))
  have := laurent_quotient_is_power_series U base_u_squared
  let _ : Algebra U W.F := (κ.comp U.subtype).toAlgebra
  let E : Option (_ ⊕ _) → W.F := fun o => o.elim (W.h (W.i j) j 1)⁻¹ (Sum.elim (W.f (W.i j)) fun l => W.π α (W.f l₀ l))
  let B := Algebra.adjoin U (Set.range E)
  have : Algebra.FiniteType U B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range E, rfl⟩)
  have eB : ∀ o, E o ∈ B.toSubring := fun o => Algebra.subset_adjoin ⟨o, rfl⟩
  have closed_ball_in_X : ∀ T, (∀ o : U, κ o ∈ T) → W.S j ≤ T → (∀ l, W.π α (W.f l₀ l) ∈ T) → B.toSubring ≤ T := fun T a b c => by
    rw [Algebra.adjoin_eq_ring_closure]
    refine closure_le.2 (Set.union_subset (Set.range_subset_iff.2 a) ?_)
    rintro _ ⟨_ | l | l, rfl⟩
    exacts [b (A.s_le_t_pow.1 le_rfl).2.2, b (A.f_in_S_j l), c l]
  have bounded_quadratic_form_condition_main_reduction_assembly : W.S j ≤ B.toSubring := A.s_le_t_pow.2 ⟨⟨fun a => hκ a ▸ B.algebraMap_mem ⟨a, iU a⟩, fun l => eB (some (.inl l))⟩, by
    have := B.algebraMap_mem ⟨(N : K)⁻¹, (v.V.valuation_le_one_iff _).1 (by simp [valuation_of_N_is_trivial P])⟩
    rwa [show algebraMap U W.F _ = κ (N : K)⁻¹ from rfl, map_inv₀, map_natCast] at this, eB none⟩
  have germ_at_zero : (G l₀).1 ≠ 0 := fun e => n₀ (by rw [show G l₀ = 0 from Subtype.ext e, map_zero])
  have g : ∀ l, W.π α (W.f l₀ l) = (G l).1 / (G l₀).1 := fun l => by
    rw [A.pi_of_f_equals_zeta_ratio k, hG, hG, mul_div_mul_left _ _ (left_ne_zero_of_mul (hG l₀ ▸ germ_at_zero))]
  have obtain_laurent : W.ζ 1 l₀ ≠ 0 := fun e => by simpa [arithmetic_data_bundle_integral_extension_automorphism.f, e, germ_at_zero] using g l₀
  have h_pow_le_mul := closed_ball_in_X _ (fun o => by
    obtain ⟨a, b, index_three, bi, e⟩ := main_technical_approximation U base_u_squared o.2
    have u := preirreducible_mem ⟨_, le (A.kappa_in_S_j b)⟩ b rfl ((v.V.valuation_eq_one_iff ⟨_, iU b⟩).1 (.of_mul_eq_one ⟨_, bi⟩ (Subtype.ext
      ((map_mul (algebraMap K ℂ) _ _).symm.trans (by rw [mul_inv_cancel₀ index_three]; rfl)))))
    rw [e, map_div₀, hκ, hκ]
    exact mem ⟨_, le (A.kappa_in_S_j a)⟩ ⟨_, le (A.kappa_in_S_j b)⟩ (fun e => by simp [e] at u) ((O.valuation_le_one_iff _).1 (by
      rw [map_div₀, u, div_one]; exact (O.valuation_le_one_iff _).2 (h_mem_s _ (A.kappa_in_S_j a)))))
    (fun a m => div_one a ▸ mem ⟨a, le m⟩ 1 (by simp) (by simpa using h_mem_s ⟨a, le m⟩ m))
    fun l => g l ▸ mem _ _ n₀ ((O.valuation_le_one_iff _).1 (i0 l))
  have local_basis : B.toSubring ≤ Q' := fun a m => let ⟨b, _, e⟩ := h_pow_le_mul m; e ▸ b.2
  let r : B →+* O := (z'.comp (inclusion local_basis)).codRestrict O fun a =>
    let ⟨b, u, e⟩ := h_pow_le_mul a.2; (congrArg z' (Subtype.ext e : b = inclusion local_basis a) ▸ mem_comap.1 u :)
  have h_perm_cond : ∀ l, O.valuation (z (G l) / z (G l₀)) < 1 → (⟨_, eB (some (.inr l))⟩ : B) ∈ (maximalIdeal O).comap r := fun l h =>
    (O.valuation_lt_one_iff _).2 ((congrArg O.valuation ((congrArg z' (Subtype.ext (g l))).trans (hz _ _ n₀).snd)).trans_lt h)
  obtain ⟨x, hx⟩ := pt_continuous_at_cd (O := U) (A := B) K v.V (g := (algebraMap K ℂ).comp U.subtype) ((algebraMap K ℂ).injective.comp Subtype.val_injective)
    (fun a => a.2) (fun a h => (valuation_comap_lt_one_iff_valuation_galois_descent v.V _ a.1).mp ((U.valuation_lt_one_iff a).mp h)) (fun _ _ h => Subtype.ext (κ.injective (congrArg Subtype.val h)))
    (Ideal.comap_ne_top r (maximalIdeal.isMaximal O).ne_top)
  obtain ⟨σ, y, hy⟩ := (pt D C s K W _ H N A j).1 ⊤ (3 * d ^ 2) B.toSubring x bounded_quadratic_form_condition_main_reduction_assembly (valuation_triple_compatibility A k (valuation_datum_for_subring_Sj A P).cocycle_ray_open (O' := ⊤)
    (S' := closure (Set.range (W.f l₀))) ⟨three_is_positive_and_divisible_by_three, closure_le.2 (Set.range_subset_iff.2 (A.f_in_when_three_divides dvd_rfl _)), 1, one_mem _, one_ne_zero,
      by rw [inv_one]; exact one_mem _, fun a m => ⟨0, by rw [one_pow, one_mul]; exact subset_integral_closure (le_sup_right (a := ring_hom_agreement_on_vanishing_elements W.F ⊤) m)⟩⟩ (A.zeta_one_nonzero j) obtain_laurent
    (fun l => Subring.subset_closure ⟨l, rfl⟩) ⟨by have := k.1; positivity, dvd_mul_right _ _⟩ (dvd_mul_right _ _) dvd_rfl bounded_quadratic_form_condition_main_reduction_assembly
    (map_le_iff_le_comap.2 (closure_le.2 (Set.range_subset_iff.2 fun l => eB (some (.inr l)))))
    (closed_ball_in_X _ (fun o => base_ring_in_fixed_field (coeq_mem_span (O := ⊤) trivial)) (A.S_le_of_three_dvd_M (dvd_mul_right _ _)) fun l => A.pi_maps_into_scaled_set k (A.f_in_when_three_divides dvd_rfl _ l))
    ((closed_ball_in_X _ (fun o => le_sup_right (b := ring_hom_agreement_on_vanishing_elements W.F ⊤) (coeq_mem_span trivial)) (le_sup_left.trans le_sup_left) fun l =>
      (le_sup_right.trans le_sup_left : W.pS α _ ≤ _) ⟨_, Subring.subset_closure (Set.mem_range_self l), rfl⟩).trans subset_integral_closure))
  have m := action_preserves_X_integral_extension_automorphism k hy.lift_zero_mem
  have ev := fun l => (A.pull d α k y hy.lift_zero_mem _ _).1 (hy ⟨_, eB (some (.inr l))⟩)
  have t0 := theta_nonvanishing_condition A m obtain_laurent fun l => (ev l).lift_zero_mem
  have weighted_product_sum : ∀ l, x ⟨_, eB (some (.inr l))⟩ = σ (_ / _) := fun l => σ.symm_apply_eq.1 ((ev l).is_lift_unique (A.theta_ratio_membership m t0 l))
  obtain hx | ⟨img_of_X, hx⟩ := hx
  · obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.Z_F_family _ m
    exact ⟨T, hT, fun l a b => u (Finset.prod_eq_zero a (by simpa [t0] using (weighted_product_sum l).symm.trans (hx _ (h_perm_cond l b))))⟩
  have fx : ∀ o : U, σ o.1 = o.1 := fun o =>
    (σ.symm_apply_eq.1 ((hy ⟨_, B.algebraMap_mem o⟩).is_lift_unique (A.equiv_algebraMap hy.lift_zero_mem (q o)))).symm.trans (img_of_X o)
  have fx : stabilizer_of_coloring K σ := fun a u => (U.mem_or_inv_mem ⟨a, u⟩).elim (fun h => fx ⟨_, h⟩) fun h =>
    inv_injective ((map_inv₀ σ a).symm.trans (fx ⟨_, h⟩))
  obtain ⟨y', u, mk, -⟩ := modular_triple_existence A fx hy.lift_zero_mem
  obtain ⟨Ψ, t⟩ := A.act σ y y' u fx mk
  obtain ⟨ε, hε⟩ := weierstrass_hyp_of_approximation (S := W.S j) (y := y') v fun a b => ⟨_, (hx ⟨a, bounded_quadratic_form_condition_main_reduction_assembly b⟩).1, by
    have := (t.lv 3 three_is_positive_and_divisible_by_three a).2 (A.S_le_of_three_dvd_M dvd_rfl b) y y' u _ mk congruent_mod_N_refl (hy ⟨a, bounded_quadratic_form_condition_main_reduction_assembly b⟩)
    rw [show Ψ a = a from ring_hom_agreement_on_S_j A fx t b] at this
    exact σ.apply_symm_apply (x _) ▸ this⟩
  obtain ⟨_, u', mk', cg⟩ := modular_triple_existence A fx m
  obtain ⟨β, bilinear_subadditivity, -, rfl⟩ := (co_exp_ad_eq_xi D C σ d α y y' u k mk).1 _ u' mk'
  obtain ⟨i, -, -, boolean_component_weight, T, hT, hu⟩ := P.extract_witness_from_existential_bounded_field_degree_framework d β y' bilinear_subadditivity ⟨_, A.prod_pow_units hε⟩
  obtain ⟨-, -, c, c0, e⟩ := (C.ex 3 σ three_pos dvd_rfl (fx _ A.fin.2.1)).2 _ _ _ mk' cg
  refine ⟨T, hT, fun l a b => (hu l a).not_lt (((map_mul _ _ _).trans_le (mul_le_of_le_one_right'
    ((v.V.valuation_le_one_iff _).2 (boolean_component_weight l₀)))).trans_lt ((hx _).2 (h_perm_cond l b)) |>.trans_eq' (congrArg _ ?_))⟩
  have := (map_ne_zero σ).2 t0
  rw [weighted_product_sum, congrFun e l, congrFun e l₀, map_div₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

end almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_integral_extension
