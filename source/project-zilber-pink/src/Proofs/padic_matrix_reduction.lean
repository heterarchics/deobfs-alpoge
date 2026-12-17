import Proofs.padic_matrix_rank
import Proofs.p_adic_matrix_limit
import Proofs.congruence_subgroup_action
import Proofs.ultrametric_valuation_frobenius
import Proofs.bounded_coeff_degree_bounds

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
open Matrix Polynomial almost_complex_lattice_automorphic.L
open Lie (commutator_x is_good_transform)
open NormedSpace (exp)
open p_adic_galois_framework (hermitian_complex_structure structure_special_element_closure_congruence pos_sqrt_matrix ev)
open expressible_by_small_shifted_circuit (stabilizer_of_coloring One)
open almost_complex_lattice_automorphic.transfer_structure_congruence (relation_M_transitive relation_M_symmetric approx_cong_mul congruent_mod_N_refl approx_cong_of_dvd)
variable {n p : ℕ} [f : Fact p.Prime]

theorem valuation_pullback_unit : unit_congruence_implies_property := fun n p _ j a h => by
  choose A hA using h
  obtain rfl : a = 1 + (2 * p : ℤ_[p]) • of A := Matrix.ext fun i i' => eq_add_of_sub_eq' (hA i i')
  exact torsion_subgroup_trivial (j.comp PadicInt.Coe.ringHom) (j.injective.comp Subtype.val_injective) _
theorem tangent_space_def : auxiliary_condition_b := fun n p _ j 𝒮 Q h => by
  letI := j.toAlgebra
  obtain ⟨τ, β, s, F, i, rfl⟩ := c_vertex_element ℚ_[p] Q
  have e : ∀ a, e_map_i_idempotent (∑ b ∈ s, β b • (F b).map (algebraMap ℚ_[p] ℂ)) (reduce_mod_p_to_complex j a) = ∑ b ∈ s, ev (.id _) (F b) (pos_sqrt_matrix a) • β b := fun a =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => (MvPolynomial.smul_eval _ _ _).trans ((mul_comm _ _).trans
      (congrArg (· * _) ((MvPolynomial.eval_map _ _ _).trans (MvPolynomial.eval₂_comp_left j (.id _) _ _).symm))))
  replace h := fun a m => linearIndependent_iff'.1 i s _ ((e a).symm.trans (h a m))
  refine ⟨fun a k => (e a).trans (Finset.sum_eq_zero fun b m => smul_eq_zero_of_left ?_ _), fun Θ k t => (map_sum _ _ _).trans
    (Finset.sum_eq_zero fun b m => (MvPolynomial.smul_eval _ _ _).trans (mul_eq_zero_of_right _ (matrix_exp_vanishing _ Θ (fun N =>
      by rw [MvPolynomial.eval₂_map]; exact k _ (fun a l => h a l b m) N) t)))⟩
  choose c c1 c2 using k
  exact tendsto_nhds_unique (padic_tendsto_zero (F b) a c c2) (tendsto_const_nhds.congr fun l => (h _ (c1 l) b m).symm)
theorem finite_decomposition_existence (block_embed : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.algebra_extension_step) : dual_galois_extension_property := fun n Φ 𝔞 c h k => by
  obtain ⟨ψ, e⟩ := block_embed _ _ ℂ ((Ideal.Quotient.mk 𝔞).comp (MvPolynomial.aeval (R := ℂ) Φ).toRingHom) (MvPolynomial.eval c)
    ((aeval_power_sum_is_integral Φ fun j => ⟨_, h j⟩).trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective))
    fun F m => k F (Ideal.Quotient.eq_zero_iff_mem.1 m)
  have : MvPolynomial.eval (fun i => ψ (Ideal.Quotient.mk 𝔞 (.X i))) = ψ.comp (Ideal.Quotient.mk 𝔞) := MvPolynomial.ringHom_ext
    (fun a => by simpa using (DFunLike.congr_fun e (.C a)).symm) (by simp)
  exact ⟨_, fun g m => by rw [this, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero],
    fun s => by simpa [this] using DFunLike.congr_fun e (.X s)⟩

abbrev zeta_eval_triple (p : ℕ) [Fact p.Prime] : sq_matrix n ℤ →+* sq_matrix n ℤ_[p] := (Int.castRingHom _).mapMatrix
abbrev product_height (m : ℕ) : sq_matrix n ℤ_[p] →+* sq_matrix n (ZMod (p ^ m)) := (PadicInt.toZModPow m).mapMatrix
abbrev matrix_int_to_zmod (N : ℕ) : sq_matrix n ℤ →+* sq_matrix n (ZMod N) := (Int.castRingHom _).mapMatrix
theorem padic_matrix_congruence_iff_mod_reduction {m : ℕ} {a b : sq_matrix n ℤ_[p]} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') ↔ product_height m a = product_height m b :=
  (forall₂_congr fun _ _ => by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]; rfl).trans
    Matrix.ext_iff
theorem padic_matrix_reduction_compat (m : ℕ) (A : sq_matrix n ℤ) : product_height m (zeta_eval_triple p A) = matrix_int_to_zmod _ A := Matrix.ext fun _ _ => map_intCast (PadicInt.toZModPow m) _
theorem padic_matrix_congruence_with_int_iff {m : ℕ} {a : sq_matrix n ℤ_[p]} {A : sq_matrix n ℤ} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - A i i') ↔ product_height m a = matrix_int_to_zmod _ A :=
  (padic_matrix_congruence_iff_mod_reduction (b := zeta_eval_triple p A)).trans (by rw [padic_matrix_reduction_compat])
theorem padic_matrix_separation {a b : sq_matrix n ℤ_[p]} (h : ∀ m, product_height m a = product_height m b) : a = b :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun m => congrFun₂ (h m) i j
theorem padic_matrix_limit_exists (u : ℕ → sq_matrix n ℤ) (h : ∀ m, congruent_mod_n (p ^ m) (u m) (u (m + 1))) : ∃ a : sq_matrix n ℤ_[p], ∀ m, product_height m a = matrix_int_to_zmod _ (u m) :=
  (p_adic_limit_matrix_exists u fun m i i' => by exact_mod_cast relation_M_symmetric (h m) i i').imp fun _ k m => padic_matrix_congruence_with_int_iff.1 (k m)
theorem extend_finset_ring_equiv {L : structure_alt_jac n} {a : sq_matrix n ℤ_[p]} {u : ℕ → sq_matrix n ℤ} (h : ∀ m, product_height m a = matrix_int_to_zmod _ (u m)) {v} (i : congruent_mod_n (p ^ 1) (v * u 1) 1)
    (k : ∀ m x, congruent_mod_n (p ^ m) (u m * ad L ℤ x) (ad L ℤ (u m *ᵥ x) * u m)) : is_good_transform L a := by
  refine ⟨(isUnit_iff_isUnit_det a).2 (by_contra fun z => ?_), fun x => padic_matrix_separation fun m => ?_⟩
  · have : Fact (1 < p ^ 1) := ⟨(pow_one p).symm ▸ f.1.one_lt⟩
    have e := congrArg det ((map_mul (matrix_int_to_zmod _) _ _).symm.trans ((transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 i).trans (map_one (matrix_int_to_zmod _))))
    rw [det_mul, ← h, ← RingHom.map_det _ a, show PadicInt.toZModPow 1 a.det = 0 from (PadicInt.ker_toZModPow 1).ge (by
      rwa [pow_one, ← PadicInt.maximalIdeal_eq_span_p]), mul_zero, det_one] at e
    exact zero_ne_one e
  choose z hz using fun i => ZMod.intCast_surjective (PadicInt.toZModPow m (x i))
  have e : ∀ (x : vec_2 n ℤ_[p]) (z : vec_2 n ℤ), (∀ i, (z i : ZMod (p ^ m)) = PadicInt.toZModPow m (x i)) →
      product_height m (ad L _ x) = matrix_int_to_zmod _ (ad L ℤ z) := fun x z h => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, h, -zsmul_eq_mul]
  rw [map_mul, map_mul, e x z hz, e _ (u m *ᵥ z) fun i => by
    simp [mulVec, dotProduct, hz, show ∀ j, PadicInt.toZModPow m (a i j) = u m i j from congrFun₂ (h m) i], h, ← map_mul, ← map_mul]
  exact transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 (k m z)

theorem matrix_eval_at_one (char_p_of : expressible_by_small_shifted_circuit.existence_of_coprime_valuation) (fin : expressible_by_small_shifted_circuit.exists_torsion_bound) (opaque_implication_3 : transfer_structure_congruence.diophantine_approximation_and_covering) : density_of_submonoid_orbit := fun D C k y l fl hk => by
  have p0 := pow_pos fl.1.pos
  choose! ρ h using fun σ (f : stabilizer_of_coloring k σ) => show ∃ a : sq_matrix D.n ℤ_[l], ∀ u, C.is_Galois_equivariant_pair σ y y u → ∀ m, product_height m a = matrix_int_to_zmod _ (u (l ^ m)) from
    let ⟨u, m⟩ := (opaque_implication_3 D C k y hk).2.1 σ f
    (padic_matrix_limit_exists _ fun i => (C.wf _ _ _ _ m).2.2.2.1 _ _ (p0 (i + 1)) (pow_dvd_pow l i.le_succ)).imp fun _ e v m' i =>
      (e i).trans (transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 ((fin D C k y hk _ (p0 i)).1 σ u v m m'))
  have mul : ∀ σ τ, stabilizer_of_coloring k σ → stabilizer_of_coloring k τ → ρ (σ * τ) = ρ σ * ρ τ := fun σ τ a b => padic_matrix_separation fun m => by
    obtain ⟨u, c⟩ := (opaque_implication_3 D C k y hk).2.1 σ a
    obtain ⟨v, d⟩ := (opaque_implication_3 D C k y hk).2.1 τ b
    rw [map_mul, h σ a u c, h τ b v d, h _ ((expressible_by_small_shifted_circuit.of_lb_and k).mul_mem a b) _ (C.mul _ _ _ _ _ _ _ d c), map_mul]
  refine ⟨ρ, fun σ f => ?_, fun k' r m σ _ le height_zero_real f => ?_⟩
  · obtain ⟨u, c⟩ := (opaque_implication_3 D C k y hk).2.1 σ f
    obtain ⟨v, -, e⟩ := C.inv _ _ _ _ c
    refine ⟨fun a => ⟨fun ⟨w, d, e⟩ => padic_matrix_separation fun m => (padic_matrix_congruence_with_int_iff.1 (e m)).trans (h σ f w d m).symm, fun e => ⟨u, c, fun m =>
      padic_matrix_congruence_with_int_iff.2 (e ▸ h σ f u c m)⟩⟩, extend_finset_ring_equiv (h σ f u c) (e _ (p0 1)) fun m x => ((C.wf _ _ _ _ c).2.2.2.2 _ (p0 m) x).1, fun i => ?_,
      fun u c m => padic_matrix_congruence_with_int_iff.2 (h σ f u c m)⟩
    induction i with
    | zero => exact padic_matrix_separation fun m => (h 1 (fun _ _ => rfl) _ ((C.one y hk.1 _ _).2 ⟨1, one_mem _,
        ((congrArg (· *ᵥ y) (gl_int_to_matrix_R_one (R := ℝ))).trans (one_mulVec y)).symm, fun _ _ => congruent_mod_N_refl⟩) m).trans ((map_one _).trans (map_one _).symm)
    | succ i e => rw [pow_succ, mul _ _ ((expressible_by_small_shifted_circuit.of_lb_and k).pow_mem f i) f, e, pow_succ]
  obtain ⟨-, E, _, e⟩ := fin D C k y hk _ (p0 m)
  obtain ⟨q, v, a, b, c⟩ := char_p_of k' (k' ⊔ E) σ r inferInstance le_sup_left f height_zero_real
  have g : stabilizer_of_coloring (k' ⊔ E) (σ⁻¹ * v.σ) := fun z h => σ.symm_apply_eq.2 (c z h)
  have g' : stabilizer_of_coloring k (σ⁻¹ * v.σ) := fun z h => g z ((le.trans le_sup_left) h)
  obtain ⟨u, d⟩ := (opaque_implication_3 D C k y hk).2.1 _ g'
  refine ⟨q, v, a, b, padic_matrix_congruence_iff_mod_reduction.2 ?_⟩
  rw [← mul_inv_cancel_left σ v.σ, mul _ _ (fun z h => f z (le h)) g', map_mul, h _ g' u d,
    show matrix_int_to_zmod _ (u _) = 1 from (transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 (e _ u (fun z h => g z (le_sup_right (a := k') h)) d)).trans (map_one (matrix_int_to_zmod _)), mul_one]

theorem frobenius_ring_hom : main_implication_chain_three_lie_algebra_padic_definitions := fun opaque_implication_3 property_N fin h_mu_property twisted_coeval_term inr S span_of_algebra_map_image D ite_choice r₀ fr r2 y k submatrix_2 hk => by
  obtain ⟨c, c', ζ, c0, z, span_of_algebra_map_image⟩ := span_of_algebra_map_image D ite_choice r₀ r2
  obtain ⟨N, triangular_action_conditions, g⟩ := (h_mu_property D _).1 k y hk
  obtain ⟨-, E, _, hE⟩ := fin D _ k y hk r₀ fr.1.pos
  have := hk.2.1
  have := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have lv : ∀ γ ∈ D.tag_of 3, gl_int_to_matrix_R ℂ γ ∈ admissible_automorphism D.L := fun γ m => by
    obtain ⟨ι⟩ := almost_complex_lattice_automorphic.E.ultrametric_frobenius_embedding.complex_padic_algcl_ring_equiv (p := 3)
    obtain ⟨a, b⟩ := ((field_property_instance D 3).1 γ).1 m
    refine inr D _ ⟨.of_mul_eq_one _ (gl_int_to_matrix_R_inv γ).1, ad_int_equivariance a⟩ ((congrArg spectral_torsion_free (Matrix.ext fun _ _ => map_intCast
      ((ι.symm.toRingHom.comp (algebraMap ℚ_[3] _)).comp PadicInt.Coe.ringHom) _)).mp
      (twisted_coeval_term _ 3 (ι.symm.toRingHom.comp (algebraMap _ _)) (zeta_eval_triple 3 γ.1) fun i i' => (IsUnit.mul_left_dvd (PadicInt.isUnit_iff.2
        (PadicInt.norm_natCast_eq_one_iff.2 (by decide : Nat.Coprime 3 2)))).2 ?_))
    simpa [one_apply] using Int.cast_dvd_cast (α := ℤ_[3]) _ _ (b i i')
  refine ⟨c, N * (c' + 3).factorial, k ⊔ E ⊔ .adjoin ℚ {ζ}, mul_pos triangular_action_conditions (Nat.factorial_pos _), inferInstance, fun q v nd o => ?_⟩
  have ok := o.mono (le_sup_left.trans le_sup_left)
  obtain ⟨γ, m⟩ := (opaque_implication_3 D _ k y hk).2.1 _ ok.span_implies
  have ev_negation_identity : c' + 3 < q := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left N)
  obtain ⟨_, e, x, w, 𝔱, _, δ, h, -⟩ := span_of_algebra_map_image q v y γ o.1 submatrix_2 (hE _ _ (o.mono (le_sup_right.trans le_sup_left)).span_implies m) (by omega)
    ((o.mono le_sup_right).span_implies ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)) (g q v (fun h => nd (h.mul_right _)) ok) m
  obtain ⟨e0, -, ho, fx, ⟨_, -, -, d0, -⟩, ⟨-, -, B, -, hB, -⟩, ⟨P, p1, p2⟩, eq⟩ := h.frob
  obtain ⟨-, a1, a2, -⟩ := property_N D x h.tor.1.1 δ ho.1 d0 ((real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x δ).mulVecLin .id)).2
    (fun a b => (coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (fx a b))) h.tor.1.2.2)
  refine ⟨e, c * e, δ, e0, mul_pos c0 e0, ⟨((isUnit_iff_isUnit_det δ).2 d0.isUnit).map (Rat.castHom ℂ).mapMatrix,
    ad_intertwining_map (Rat.castHom ℂ) ho.1⟩, a1, fun b r => ⟨a2 b r, P, p1, ?_⟩, fun l fl j a lq ⟨u, m', ha⟩ => ?_⟩
  · have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ δ (p := aeval (C ((q : ℚ) ^ c) * X) P) 
      ((aeval_algHom_apply ((aeval δ).restrictScalars ℤ) _ P).symm.trans ((congrArg (aeval · P) (by
        simp [Algebra.smul_def])).trans p2))) (mem_rootSet.1 r).2
    exact (congrArg (aeval · P) (by simp)).trans ((aeval_algHom_apply ((aeval b).restrictScalars ℤ) _ P).trans this)
  have cp := (Nat.coprime_primes fl.1 v.hp.1).2 lq
  have L : ∀ i, frobenius_lift_framework.OpSubgroupStructure q (3 * l ^ i) := fun i => ⟨mul_pos three_pos (pow_pos fl.1.pos i), dvd_mul_right _ _,
    .mul_left ((Nat.coprime_primes Nat.prime_three v.hp.1).2 (by omega)) (cp.pow_left i)⟩
  obtain ⟨W, hW⟩ := padic_matrix_limit_exists (p := l) (fun i => (w (3 * l ^ i)).1) fun i => approx_cong_of_dvd (dvd_mul_left _ 3)
    ((h.galois_equivariant_pair_implies_approx_sequence _ (L i)).2 _ (L _) (mul_dvd_mul_left 3 (pow_dvd_pow l i.le_succ)))
  have scaled_height := extend_finset_ring_equiv (L := D.L) hW (v := (w (3 * l ^ 1))⁻¹.1) (by rw [Units.inv_mul]; exact congruent_mod_N_refl) fun i x =>
    (((field_property_instance D 3).1 _).1 (h.galois_equivariant_pair_implies_approx_sequence _ (L i)).1).1.1 x ▸ congruent_mod_N_refl
  have eval2_hom_from_subring : ∀ A : sq_matrix D.n ℤ, ideal_map_preservation j (zeta_eval_triple l A) = A.map Int.cast := fun A => Matrix.ext fun _ _ =>
    map_intCast (j.comp PadicInt.Coe.ringHom) _
  refine ⟨ideal_map_preservation j W, ?_, ?_⟩
  · have i := lv _ (inv_mem (h.galois_equivariant_pair_implies_approx_sequence _ (L 2)).1)
    rw [← one_mul (ideal_map_preservation j W), ← (gl_int_to_matrix_R_inv (w (3 * l ^ 2))).1, mul_assoc]
    refine mul_mem (lv _ (h.galois_equivariant_pair_implies_approx_sequence _ (L 2)).1) (inr D _ ⟨(IsUnit.of_mul_eq_one _ (gl_int_to_matrix_R_inv _).1).mul (scaled_height.1.map _),
      (property_downward i).1.mul (ad_intertwining_map _ scaled_height.2)⟩ ((congrArg spectral_torsion_free ((map_mul (ideal_map_preservation j) _ W).trans (congrArg (· * _) (eval2_hom_from_subring _)))).mp
        (twisted_coeval_term _ l j _ fun s t => (two_p_dvd_p_squared_in_zp l).trans (padic_matrix_congruence_iff_mod_reduction.2 ?_ s t))))
    rw [map_mul, padic_matrix_reduction_compat, hW, ← map_mul, Units.inv_mul, map_one, map_one]
  generalize finset_product_norm_ratio : q ^ _ = d at hB
  have k : W * zeta_eval_triple l B = d • (a ^ (c * e) * W) := padic_matrix_separation fun i => by
    obtain ⟨s, A, hA⟩ := eq _ (L i)
    have t : q ^ s • ((w (3 * l ^ i)).1 * B - d • (γ (3 * l ^ i) ^ (c * e) * (w (3 * l ^ i)).1)) = l ^ i • (3 * d) • A :=
      Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (show (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _ by
        rw [map_nsmul, map_sub, map_mul _ _ B, map_nsmul, map_nsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix B = _ from hB,
          mul_smul_comm]
        simp only [← Nat.cast_smul_eq_nsmul ℚ]
        push_cast at hA ⊢
        linear_combination (norm := skip) (d : ℚ) • hA
        simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom, frobenius_lift_framework.map_int_to_rat]
        module)
    replace t := congrArg (matrix_int_to_zmod (l ^ i)) t
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)), ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)) (l ^ i),
      ZMod.natCast_self, zero_smul, ((ZMod.isUnit_iff_coprime _ _).2 (cp.symm.pow s i)).smul_eq_zero, map_sub, sub_eq_zero] at t
    rw [map_mul, map_nsmul, map_mul, map_pow, padic_matrix_reduction_compat, hW, padic_matrix_congruence_with_int_iff.1 (ha i), ← map_mul, t, map_nsmul, map_mul, map_pow,
      show matrix_int_to_zmod (l ^ i) (u _) = matrix_int_to_zmod _ (γ (3 * l ^ i)) from transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 (relation_M_transitive ((fin D _ k y hk _ (pow_pos fl.1.pos i)).1 _ _ _ m' m)
        (((S.C D).wf _ _ _ _ m).2.2.2.1 _ _ (L i).1 (dvd_mul_left _ 3)))]
  replace k := congrArg (ideal_map_preservation j) k
  rw [map_mul, map_nsmul, map_mul, map_pow, eval2_hom_from_subring, show B.map Int.cast = (d : ℂ) • le_pow_base_bound δ ^ e from .trans (Matrix.ext fun s t => by
    simpa [frobenius_lift_framework.map_int_to_rat] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hB s t)) (congrArg _ (map_pow (Rat.castHom ℂ).mapMatrix δ e)),
    mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 (finset_product_norm_ratio ▸ pow_ne_zero _ v.hp.1.ne_zero)) k

end almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
