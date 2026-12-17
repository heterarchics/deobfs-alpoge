import Proofs.galois_integral_extension
import Proofs.integral_closure_localization
import Proofs.complex_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded Subring

theorem ring_hom_extension_to_complex (τ : algebraic_closure_Q_in_C →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ c : algebraic_closure_Q_in_C, σ c = τ c :=
  (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main algebraic_closure_Q_in_C.toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)).1 τ
theorem int_equality_from_all_zmod {S R k : Type} [CommRing S] [CommRing R] [Field k] [IsAlgClosed k] {φ : S →+* R} (i : φ.IsIntegral)
    (j : Function.Injective φ) (ε : S →+* k) : ∃ ε' : R →+* k, ε'.comp φ = ε := by
  algebraize [φ]
  haveI := RingHom.ker_isPrime ε
  obtain ⟨q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := R) (RingHom.ker ε) ⊥
    ((RingHom.injective_iff_ker_eq_bot φ).1 j ▸ bot_le :)
  haveI : q.LiesOver (RingHom.ker ε) := ⟨e.symm⟩
  letI := ε.kerLift.toAlgebra
  haveI : FaithfulSMul (S ⧸ RingHom.ker ε) k := (faithfulSMul_iff_algebraMap_injective _ _).2 ε.kerLift_injective
  haveI : Module.IsTorsionFree (S ⧸ RingHom.ker ε) (R ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let ψ : (R ⧸ q) →ₐ[S ⧸ RingHom.ker ε] k := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk q), RingHom.ext fun a => ψ.commutes (Ideal.Quotient.mk _ a)⟩
section
variable {F : Type} [Field F] [CharZero F] {S : Subring F} {a : F}
def imag_det_def (S : Subring F) : Subring F where
  carrier := {a | ∃ n : ℕ, n ≠ 0 ∧ n * a ∈ S}
  mul_mem' := fun ⟨n, n0, u⟩ ⟨k, kappa_injective, w⟩ => ⟨n * k, mul_ne_zero n0 kappa_injective, by convert mul_mem u w using 1; push_cast; ring⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨n, n0, u⟩ ⟨k, kappa_injective, w⟩ => ⟨n * k, mul_ne_zero n0 kappa_injective, by
    convert add_mem (mul_mem (natCast_mem S k) u) (mul_mem (natCast_mem S n) w) using 1; push_cast; ring⟩
  zero_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨n, n0, u⟩ => ⟨n, n0, by simpa using u⟩
theorem subring_le_fractional : S ≤ imag_det_def S := fun a u => ⟨1, one_ne_zero, by simpa using u⟩
theorem instance_inference : letI := (inclusion (subring_le_fractional (S := S))).toAlgebra; IsLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) (imag_det_def S) := by
  letI := (inclusion (subring_le_fractional (S := S))).toAlgebra
  refine ⟨?_, fun ⟨a, n, n0, u⟩ => ⟨⟨⟨_, u⟩, _, n, mem_nonZeroDivisors_of_ne_zero n0, rfl⟩, Subtype.ext (mul_comm _ _)⟩,
    fun e => ⟨1, congrArg _ (inclusion_injective _ e)⟩⟩
  rintro ⟨_, n, m, rfl⟩
  have : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (nonZeroDivisors.ne_zero m)
  exact .of_mul_eq_one ⟨(n : F)⁻¹, n, nonZeroDivisors.ne_zero m, by simp [this]⟩ (Subtype.ext (mul_inv_cancel₀ this))
theorem integral_element_clears_denominator_integral_extension_automorphism (i : IsIntegral (imag_det_def S) a) : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral S (n * a) := by
  letI := (inclusion (subring_le_fractional (S := S))).toAlgebra
  haveI := instance_inference (S := S)
  haveI : IsScalarTower S (imag_det_def S) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, n, m, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) a
  exact ⟨n, nonZeroDivisors.ne_zero m, u⟩
theorem fractional_subring_hom_extension {k : Type} [Field k] [CharZero k] (ε : S →+* k) : ∃ ε' : imag_det_def S →+* k, ε'.comp (inclusion subring_le_fractional) = ε := by
  letI := (inclusion (subring_le_fractional (S := S))).toAlgebra
  haveI := instance_inference (S := S)
  exact ⟨_, IsLocalization.lift_comp (M := (nonZeroDivisors ℕ).map (Nat.castRingHom S)) (by
    rintro ⟨_, n, m, rfl⟩; simpa using nonZeroDivisors.ne_zero m)⟩
end
theorem trivial_valuation_of_nonzero {a : ℂ} (n : a ≠ 0) : (⊤ : ValuationSubring ℂ).valuation a = 1 :=
  ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨a, trivial⟩).1 (.of_mul_eq_one ⟨a⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ n)))
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {σ τ : ℂ ≃+* ℂ} {y y' y'' : vec_2 D.n ℝ} {u u' : ℕ → sq_matrix D.n ℤ} {M : ℕ} {K : filtration_structure_filtration_weight_decomposition}
theorem inverse_twist_relation (h : C.is_Galois_equivariant_pair σ y y' u) : ∃ w, C.is_Galois_equivariant_pair σ.symm y' y w ∧ ∀ N, 0 < N → congruent_mod_n N (w N * u N) 1 ∧ congruent_mod_n N (u N * w N) 1 := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w', -, c⟩ := C.inv _ _ _ _ a
  refine ⟨w, a, fun N n => ⟨b N n, relation_M_transitive (relation_M_multiplicative (relation_M_transitive (B := w' N * w N * u N) ?_ ?_) congruent_mod_N_refl) (c N n)⟩⟩
  · simpa using relation_M_multiplicative (relation_M_symmetric (c N n)) (congruent_mod_N_refl (A := u N))
  · simpa [mul_assoc] using relation_M_multiplicative (congruent_mod_N_refl (A := w' N)) (b N n)
theorem uniqueness_up_to_group_action (h : C.is_Galois_equivariant_pair σ y y' u) (h' : C.is_Galois_equivariant_pair σ y y'' u') (m : 0 < M) (e : congruent_mod_n M (u M) (u' M)) : ∃ γ ∈ D.tag_of M, y'' = multiplicative_action_instance γ y' := by
  obtain ⟨γ, k, a, b⟩ := two_relations_factor h h'
  obtain ⟨w, -, c⟩ := inverse_twist_relation h
  refine ⟨γ, mem_set_iff_norm_and_coprime.2 ⟨(mem_set_iff_norm_and_coprime.1 k).1, relation_M_transitive ?_ (relation_M_transitive (relation_M_multiplicative (relation_M_symmetric (relation_M_transitive e (b M m))) congruent_mod_N_refl) (c M m).2)⟩, a⟩
  simpa [mul_assoc] using relation_M_multiplicative (congruent_mod_N_refl (A := γ.1)) (relation_M_symmetric (c M m).2)
theorem structure_special_element_closure_congruence.at (h : structure_special_element_closure_congruence C σ M) (l : chain_threshold_structure M) (m : y ∈ D.X) : ∃ y' u, C.is_Galois_equivariant_pair σ y y' u ∧ congruent_mod_n M (u M) 1 :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨y', w, c, d⟩ := C_relation_eval_divisibility a l.1 l.2 m; ⟨y', w, c, relation_M_transitive d b⟩
theorem refl_relation_trivial_unit (m : y ∈ D.X) : C.is_Galois_equivariant_pair (.refl ℂ) y y fun _ => 1 := by simpa [gl_rep_one] using action_element_satisfies_C_relation (C := C) (one_mem _) m
theorem structure_special_element_closure_congruence.identity_2 : structure_special_element_closure_congruence C (.refl ℂ) M := ⟨_, _, _, refl_relation_trivial_unit (mem_connectedComponentIn D.mem), congruent_mod_N_refl⟩
theorem structure_special_element_closure_congruence.symm (h : structure_special_element_closure_congruence C σ M) (l : chain_threshold_structure M) : structure_special_element_closure_congruence C σ.symm M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨w, c, d⟩ := inverse_twist_relation a
  ⟨_, _, w, c, relation_M_transitive (by simpa using relation_M_multiplicative (congruent_mod_N_refl (A := w M)) (relation_M_symmetric b)) (d M l.1).1⟩
theorem structure_special_element_closure_congruence.trans (h : structure_special_element_closure_congruence C σ M) (h' : structure_special_element_closure_congruence C τ M) (l : chain_threshold_structure M) : structure_special_element_closure_congruence C (σ.trans τ) M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨_, _, c, d⟩ := h'.at l (C.wf _ _ _ _ a).2.1
  ⟨_, _, _, C.mul _ _ _ _ _ _ _ a c, by simpa using relation_M_multiplicative d b⟩
theorem structure_special_element_closure_congruence.divisibility_lift_from_elements (h : structure_special_element_closure_congruence C σ M) (m : 0 < M) {M' : ℕ} (l : M' ∣ M) : structure_special_element_closure_congruence C σ M' :=
  let ⟨_, _, _, a, b⟩ := h; ⟨_, _, _, a, relation_M_transitive (lift_matches_truncation a m l) (approx_cong_of_dvd l b)⟩
theorem stabilizer_of_coloring.symm (h : stabilizer_of_coloring K σ) : stabilizer_of_coloring K σ.symm := fun a m => σ.symm_apply_eq.2 (h a m).symm
theorem stabilizer_of_coloring.trans (h : stabilizer_of_coloring K σ) (h' : stabilizer_of_coloring K τ) : stabilizer_of_coloring K (σ.trans τ) := fun a m => (congrArg τ (h a m)).trans (h' a m)
theorem commuting_ad_eigenvalue_action [FiniteDimensional ℚ K] (h : ∀ a : 𝓞 K, σ (a : K) = (a : K)) : stabilizer_of_coloring K σ := fun a m => by
  haveI : NumberField K := ⟨⟩
  obtain ⟨b, c, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = (b : K) / (c : K) from (congrArg Subtype.val e).symm, map_div₀, h, h]
variable {V : ValuationSubring ℂ}
theorem direct_sum_decomposition.symm (h : direct_sum_decomposition V σ) : direct_sum_decomposition V σ.symm := fun x a => by
  simpa using (h _ (a.algHom σ.symm.toRingHom.toRatAlgHom)).symm
theorem direct_sum_decomposition.trans (h : direct_sum_decomposition V σ) (h' : direct_sum_decomposition V τ) : direct_sum_decomposition V (σ.trans τ) := fun x a => (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
end

namespace arithmetic_data_bundle_integral_extension_automorphism
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {y y' : vec_2 D.n ℝ} {a a' a'' : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' : ℕ} {i : Fin (C.r 3)} {j : Fin W.n} {σ τ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ} {u₀ : sq_matrix D.n ℤ} {Ψ : W.F ≃+* W.F}
  {V : ValuationSubring ℂ}
theorem join_bound : W.integral_closure_subring_valuation_subring_equivalence_2 (S ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤) ≤ imag_det_def (W.integral_closure_subring_valuation_subring_equivalence_2 S) := fun a h => by
  have : S ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤ ≤ W.integral_closure_subring_valuation_subring_equivalence_2 (imag_det_def S) := sup_le (subring_le_fractional.trans subset_integral_closure) (integral_closure_le_of_mem fun c _ =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict (imag_det_def S) fun q =>
      ⟨q.den, q.den_ne_zero, (congrArg (· ∈ S) (by rw [← map_natCast (Rat.castHom W.F), ← map_mul, q.den_mul_eq_num, map_intCast])).mpr
        (intCast_mem S q.num)⟩) _ (Subsingleton.elim _ _))
  exact integral_element_clears_denominator_integral_extension_automorphism (integral_closure_monotone_valuation_subring_equivalence this h)
theorem extend_ring_hom_to_join (ε : S →+* ℂ) : ∃ ε' : W.integral_closure_subring_valuation_subring_equivalence_2 (S ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤) →+* ℂ, ε'.comp (inclusion (le_sup_left.trans subset_integral_closure)) = ε := by
  obtain ⟨ε₁, rfl⟩ := int_equality_from_all_zmod (φ := inclusion (subset_integral_closure (S := S))) (fun a => integralClosure.isIntegral a) (inclusion_injective _) ε
  obtain ⟨ε₂, rfl⟩ := fractional_subring_hom_extension ε₁
  exact ⟨ε₂.comp (inclusion join_bound), rfl⟩
theorem bounded_top_le_valuation : W.B ⊤ M i ≤ imag_det_def (W.B O M i) := fun _ h =>
  let ⟨n, a, b⟩ := join_bound (S := W.Z O i) (integral_closure_monotone_of_subset (Z_O_i_le_S le_sup_right fun l => le_sup_left (a := W.Z O i) (f_i_l_in_Z_O_i l)) h.2)
  ⟨n, a, mul_mem (natCast_mem _ n) h.1, b⟩
theorem valuation_sup_bound_valuation_subring_equivalence (l : S ≤ S' ⊔ ring_hom_agreement_on_vanishing_elements W.F O) : imag_det_def S ≤ S' ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤ := fun a ⟨n, n0, h⟩ => by
  simpa [n0] using mul_mem (le_sup_right (a := S') (coeq_mem_span (O := ⊤) (c := (n : algebraic_closure_Q_in_C)⁻¹) trivial)) (sup_le_sup_left (integral_closure_monotone_integral_extension_automorphism le_top) _ (l h))
theorem group_action_on_matroid.c (h : W.group_action_on_matroid σ u Ψ) (c : algebraic_closure_Q_in_C) : Ψ (algebraMap _ _ c) = algebraMap _ _ (e_is_idempotent σ c) := h.cs c _ rfl
theorem group_action_on_matroid.c' (h : W.group_action_on_matroid σ u Ψ) (c : algebraic_closure_Q_in_C) : Ψ.symm (algebraMap _ _ c) = algebraMap _ _ (e_is_idempotent σ.symm c) :=
  Ψ.symm_apply_eq.2 (h.cs _ c (σ.apply_symm_apply _).symm).symm
theorem group_action_on_matroid.integral_closure_subring_valuation_subring_equivalence_2 (h : W.group_action_on_matroid σ u Ψ) (d : direct_sum_decomposition V σ) : Ψ a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z V.toSubring i) ↔ a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z V.toSubring i) := by
  have k : ∀ (σ : ℂ ≃+* ℂ) (Ψ : W.F ≃+* W.F), direct_sum_decomposition V σ → (∀ c, Ψ (algebraMap _ _ c) = algebraMap _ _ (e_is_idempotent σ c)) →
      (∀ l, Ψ (W.f i l) = W.f i l) → ∀ a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z V.toSubring i), Ψ a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z V.toSubring i) := fun σ Ψ d c f a =>
    integral_closure_ring_hom_image Ψ.toRingHom fun s m => subset_integral_closure (Z_O_i_le_S (S := (W.Z V.toSubring i).comap Ψ.toRingHom) (integral_closure_le_of_mem fun x u =>
      (congrArg (· ∈ W.Z V.toSubring i) (c x)).mpr (le_sup_left (a := ring_hom_agreement_on_vanishing_elements _ _) (coeq_mem_span ((d _ (mem_algebraicClosure_iff.1 x.2)).2 u))))
      (fun l => (congrArg (· ∈ W.Z V.toSubring i) (f l)).mpr (f_i_l_in_Z_O_i l)) m)
  exact ⟨fun m => Ψ.symm_apply_apply a ▸ k _ _ d.symm h.c' (fun l => Ψ.symm_apply_eq.2 (h.fx i l).symm) _ m, k _ _ d h.c (h.fx i) a⟩
theorem group_action_on_matroid.B (h : W.group_action_on_matroid σ u Ψ) (d : direct_sum_decomposition V σ) (l : chain_threshold_structure M) : Ψ a ∈ W.B V.toSubring M i ↔ a ∈ W.B V.toSubring M i :=
  and_congr (h.lv M l a).1 (h.integral_closure_subring_valuation_subring_equivalence_2 d)
theorem compatible_data.congr_pred {u₁ : sq_matrix D.n ℤ} (h : W.compatible_data σ M u₀ a a') (e : congruent_mod_n M u₁ u₀) : W.compatible_data σ M u₁ a a' := fun y y' w z m c => h y y' w z m (relation_M_transitive c e)
theorem compatible_data.divisibility_lift_from_elements (h : W.compatible_data σ M u₀ a a') (m : 0 < M') (l : M ∣ M') : W.compatible_data σ M' u₀ a a' := fun y y' w z k c =>
  h y y' w z k (relation_M_transitive (lift_matches_truncation k m l) (approx_cong_of_dvd l c))
theorem valuation_subring_properties.span_implies {N p : ℕ} {v : transcendental_witness p} (P : W.valuation_subring_properties N v) [FiniteDimensional ℚ K] (d : direct_sum_decomposition v.V σ) : stabilizer_of_coloring K σ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ v.V → ∃ w : v.V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a m u => ⟨⟨_, sub_mem ((d a ((Algebra.IsAlgebraic.isAlgebraic (⟨a, m⟩ : K)).algHom K.val)).2 u) u⟩, by simp⟩
    | succ n ih =>
      intro a m u
      obtain ⟨z, e⟩ := P.pr.2.2.2 a m u
      refine (ih _ (div_mem (sub_mem m (intCast_mem K z)) (natCast_mem K p)) e).imp fun w hw => ?_
      rw [pow_succ', mul_assoc, ← hw, map_div₀, map_sub, map_intCast, map_natCast]; field_simp; ring
  have e : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m u => by
    obtain ⟨w, hw⟩ := k 0 a m u
    have := P.pr.2.2.1.toIsHausdorff.haus w fun n => by
      obtain ⟨x, hx⟩ := k n a m u
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨x, Subtype.ext (by simpa using hw.symm.trans hx)⟩
    simpa [this, sub_eq_zero] using hw
  exact fun a m => (v.V.mem_or_inv_mem a).elim (e a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (e _ (inv_mem m) u))
theorem valuation_subring_properties.nonunit_iff_valuation_lt_one {N p : ℕ} {v : transcendental_witness p} (P : W.valuation_subring_properties N v) : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := ((P.pr.1.coprime_iff_not_dvd.2 fun d => P.pr.2.1 (d.mul_left 3)).cast : IsCoprime (p : v.V) N)
  refine (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u => ?_))
  exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right u))

variable {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} (A : W.main_axioms_valuation_subring_equivalence H N)
include A
namespace main_axioms_valuation_subring_equivalence
theorem equiv_fixes_S_elements (h : W.group_action_on_matroid σ u Ψ) (k : stabilizer_of_coloring K σ) (m : a ∈ W.S j) : Ψ a = a := by
  have c : ∀ b, Ψ (W.κ b) = W.κ b := fun b => let ⟨c, e, _, w⟩ := A.entropy_bound_function b; w ▸ h.cs c c (e ▸ k _ (b : K).2).symm
  refine (A.s_le_t_pow (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨c, h.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ ?_)⟩ m
  exact eval2_mv_poly_in_S (S := Ψ.toRingHom.eqLocus (.id _)) c (h.fx _) _
theorem modular_triple_existence (k : stabilizer_of_coloring K σ) : structure_special_element_closure_congruence C σ 3 :=
  ⟨_, (C.ex 3 σ three_pos dvd_rfl (k _ A.fin.2.1)).1 _ (mem_connectedComponentIn D.mem)⟩
theorem subset_implies (l : W.S j ≤ S) (h : W.eigenframe_def S σ) : stabilizer_of_coloring K σ :=
  haveI := A.fin.1; commuting_ad_eigenvalue_action fun a => let ⟨c, e, _, w⟩ := A.entropy_bound_function a; e ▸ h c (w ▸ l (A.kappa_in_S_j a))
theorem algebra_map_satisfies_divisibility_equivariance (c : algebraic_closure_Q_in_C) : W.compatible_data σ M u₀ (algebraMap _ _ c) (algebraMap _ _ (e_is_idempotent σ c)) := fun _ _ _ _ m _ e =>
  (A.equiv_algebraMap e.1 c).is_lift_unique e ▸ A.equiv_algebraMap (C.wf _ _ _ _ m).2.1 _
theorem conjugate_subalgebra_exists (l : 0 < M) (m : a' ∈ W.OpSubgroupStructure M)
    (h : ∀ y z, W.set_indicator_representation y a z → ∃ y' u, C.is_Galois_equivariant_pair σ y y' u ∧ congruent_mod_n M (u M) u₀ ∧ W.set_indicator_representation y' a' (σ z)) : W.compatible_data σ M u₀ a a' := fun y _ _ z k c e => by
  obtain ⟨_, _, k', c', e'⟩ := h y z e
  obtain ⟨γ, g, rfl⟩ := uniqueness_up_to_group_action k' k l (relation_M_transitive c' (relation_M_symmetric c))
  exact A.relation_preserved_under_gamma_action g m e'
theorem refl_satisfies (l : 0 < M) (m : a ∈ W.OpSubgroupStructure M) : W.compatible_data (.refl ℂ) M 1 a a := A.conjugate_subalgebra_exists l m fun _ _ e => ⟨_, _, refl_relation_trivial_unit e.1, congruent_mod_N_refl, e⟩
theorem eq_respects_isomorphism (k : stabilizer_of_coloring K σ) (m : C.is_Galois_equivariant_pair σ y y' u) (l : 0 < M) (h : W.compatible_data σ M (u M) a a') (h' : W.compatible_data σ M (u M) a a'') : a' = a'' := by
  classical
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  obtain ⟨L, q, e⟩ := A.compatible_structure_canonical_family (Ψ.symm (a' - a''))
  obtain ⟨x, r, t⟩ := A.den {a, Ψ.symm (a' - a'')}
  obtain ⟨z, e1, -⟩ := t a (by simp)
  obtain ⟨z', e2, g_inverse_lipschitz⟩ := t (Ψ.symm (a' - a'')) (by simp)
  obtain ⟨x', w, n, g⟩ := C_relation_eval_divisibility m (mul_pos l q.1) (q.2.mul_left M) r
  have cg : ∀ Q, Q ∣ M * L → congruent_mod_n Q (w Q) (u Q) := fun Q d =>
    relation_M_transitive (lift_matches_truncation n (mul_pos l q.1) d) (relation_M_transitive (approx_cong_of_dvd d g) (relation_M_symmetric (lift_matches_truncation m (mul_pos l q.1) d)))
  have := (c.lv L q _).2 e x x' w z' n (cg _ (dvd_mul_left _ _)) e2
  rw [Ψ.apply_symm_apply] at this
  have := this.is_lift_unique ((h x x' w z n (cg _ (dvd_mul_right _ _)) e1).sub_2 (h' x x' w z n (cg _ (dvd_mul_right _ _)) e1))
  exact sub_eq_zero.1 ((map_eq_zero Ψ.symm).1 (g_inverse_lipschitz (by simpa using this)))
theorem exists_divisibility_characterization (k : stabilizer_of_coloring K σ) (l : chain_threshold_structure M) (m : structure_special_element_closure_congruence C σ M) : ∃ u Ψ, W.group_action_on_matroid σ u Ψ ∧ ∀ a ∈ W.OpSubgroupStructure M, ∀ a', W.compatible_data σ M 1 a a' ↔ Ψ a = a' := by
  obtain ⟨_, _, u, m, g⟩ := m
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  exact ⟨u, Ψ, c, fun a e a' => ⟨fun h => A.eq_respects_isomorphism k m l.1 ((c.lv M l a).2 e) (h.congr_pred g), fun h => h ▸ ((c.lv M l a).2 e).congr_pred (relation_M_symmetric g)⟩⟩
theorem divisibility_subring_existence (k : stabilizer_of_coloring K σ) (l : chain_threshold_structure M) : ∃ T : Subring W.F, ∀ a ∈ W.OpSubgroupStructure M, a ∈ T ↔ W.compatible_data σ M 1 a a := by
  by_cases m : structure_special_element_closure_congruence C σ M
  · obtain ⟨_, Ψ, -, h⟩ := A.exists_divisibility_characterization k l m
    exact ⟨Ψ.toRingHom.eqLocus (.id _), fun a e => (h a e a).symm⟩
  · exact ⟨⊤, fun a _ => ⟨fun _ y y' u _ q c => (m ⟨y, y', u, q, c⟩).elim, fun _ => trivial⟩⟩
theorem unit_divides_all_in_localization (k : stabilizer_of_coloring K σ) (l : chain_threshold_structure M) (m : a ∈ W.S j) : W.compatible_data σ M u₀ a a := fun y y' u z q _ e => by
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k q
  exact A.equiv_fixes_S_elements c k m ▸ (c.lv M l a).2 (A.S_le_of_three_dvd_M l.2 m) y y' u z q congruent_mod_N_refl e
theorem lie_correspondence_transitive (l : chain_threshold_structure M) (m : structure_special_element_closure_congruence C σ M) (m' : structure_special_element_closure_congruence C τ M) (e : a'' ∈ W.OpSubgroupStructure M) (h : W.compatible_data σ M 1 a a') (h' : W.compatible_data τ M 1 a' a'') :
    W.compatible_data (σ.trans τ) M 1 a a'' := A.conjugate_subalgebra_exists l.1 e fun y z q =>
  let ⟨_, _, b, c⟩ := m.at l q.1; let ⟨_, _, b', c'⟩ := m'.at l (C.wf _ _ _ _ b).2.1
  ⟨_, _, C.mul _ _ _ _ _ _ _ b b', by simpa using relation_M_multiplicative c' c, h' _ _ _ _ b' c' (h _ _ _ _ b c q)⟩
theorem divisibility_symmetry (k : stabilizer_of_coloring K σ) (l : chain_threshold_structure M) (m : structure_special_element_closure_congruence C σ M) (e : a' ∈ W.OpSubgroupStructure M) (h : W.compatible_data σ M 1 a a') : W.compatible_data σ.symm M 1 a' a := by
  obtain ⟨_, Ψ, c, w⟩ := A.exists_divisibility_characterization k.symm l (m.symm l)
  have := A.lie_correspondence_transitive l m (m.symm l) ((c.lv M l _).1.2 e) h ((w _ e _).2 rfl)
  rw [RingEquiv.self_trans_symm] at this
  exact (w _ e _).2 (A.ext fun y z q => this _ _ _ _ (refl_relation_trivial_unit q.1) congruent_mod_N_refl q).symm
theorem valuation_sandwich (n : V.valuation N = 1) (l : chain_threshold_structure M) (h : W.S j ≤ S) (h' : S ≤ W.S j ⊔ W.B V.toSubring M (W.i j)) :
    W.growth_bound_structure V.toSubring M (W.i j) S := by
  refine ⟨l, h'.trans (sup_le (A.S_le_of_three_dvd_M l.2) inf_le_left), _, A.S_le_of_three_dvd_M l.2 (A.h_in_S_j j), (A.gen j).2.1,
    subset_integral_closure (le_sup_left (a := S) (h (A.s_le_t_pow.1 le_rfl).2.2)), fun a m => ?_⟩
  obtain ⟨n, u⟩ := (sup_le ((le_sup_left.trans (A.S_join_F_valuation_subring_via_vanishing_invariant V n).le).trans fun _ ⟨n, u⟩ => ⟨n, subset_integral_closure u⟩) (inf_le_right.trans (subring_le_integral_closure_integral_extension_automorphism _)) :
    W.S j ⊔ W.B V.toSubring M (W.i j) ≤ alpha_mul_w_zero _ _ (subset_integral_closure (A.h_i_j_one_in_Z V))) (h' m)
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem (subset_integral_closure (A.h_i_j_one_in_Z V)) u⟩
theorem gauss_sum_unit_mul_invariance (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, IsUnit (⟨_, A.f_in_S_j l⟩ : W.S j) := by
  obtain ⟨T, m, q⟩ := A.U_j_factorization j
  refine ⟨T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  refine .of_mul_eq_one (⟨_, eval2_mv_poly_in_S A.kappa_in_S_j A.f_in_S_j P⟩ * ⟨_, (A.s_le_t_pow.1 le_rfl).2.2⟩) (Subtype.ext ?_)
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [arithmetic_data_bundle_integral_extension_automorphism.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
theorem sigma_mu_in_BX (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.growth_bound_structure O M (W.i j) S) : ∃ (σ : ℂ ≃+* ℂ) (y : _), W.triplet_structure y (σ.symm.toRingHom.comp ε) := by
  obtain ⟨lv, sl, h, hl, h0, hi, k⟩ := o
  obtain ⟨ε, rfl⟩ := extend_ring_hom_to_join ε
  have b : W.B ⊤ M (W.i j) ≤ W.integral_closure_subring_valuation_subring_equivalence_2 (S ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤) := inf_le_right.trans (integral_closure_monotone_of_subset (A.Z_bounded_by_S_join_finite_range_eventually_constant.trans (sup_le_sup_right l _)))
  obtain ⟨σ, e⟩ := ring_hom_extension_to_complex (ε.comp ((algebraMap algebraic_closure_Q_in_C W.F).codRestrict _ fun c => subset_integral_closure (le_sup_right (a := S) (coeq_mem_span trivial))))
  obtain ⟨T, m, q⟩ := A.gauss_sum_unit_mul_invariance j
  obtain ⟨y, u⟩ := A.special_mu_set M _ (σ.symm.toRingHom.comp (ε.comp (inclusion b))) lv (fun a c w => σ.symm_apply_eq.2
    ((congrArg ε (Subtype.ext w)).trans (e c).symm)) (A.zeta_one_nonzero j) ⟨T, m, fun r t a w => (congrArg (fun x => σ.symm (ε x)) (Subtype.ext w)).trans_ne
      ((q r t).map (σ.symm.toRingHom.comp (ε.comp (inclusion (l.trans (le_sup_left.trans subset_integral_closure)))))).ne_zero⟩
  have hb : h ∈ W.B ⊤ M (W.i j) := let ⟨n, w⟩ := k 1 (one_mem _)
    ⟨hl, integral_closure_monotone_of_subset (Z_O_i_monotone le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w))⟩
  have n : σ.symm (ε ⟨h, b hb⟩) ≠ 0 := ((IsUnit.of_mul_eq_one ⟨h⁻¹, integral_closure_monotone_of_subset (sup_le_sup_left (integral_closure_monotone_integral_extension_automorphism le_top) _) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map (σ.symm.toRingHom.comp ε)).ne_zero
  refine ⟨σ, y, fun a => ?_⟩
  obtain ⟨r, w⟩ := k a a.2
  convert A.bounded_div_instance (u ⟨_, mul_mem (pow_mem hl _) (sl a.2), integral_closure_monotone_of_subset (Z_O_i_monotone le_top) w⟩) ((u ⟨h, hb⟩).pow (r + 1)) (pow_ne_zero _ n) using 1
  · simp [h0]
  · refine eq_div_of_mul_eq (pow_ne_zero _ n) ?_
    rw [mul_comm, ← map_pow]
    exact (map_mul (σ.symm.toRingHom.comp ε) _ _).symm
theorem pt_continuous_at_cd (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.growth_bound_structure O M (W.i j) S) (h : ∀ (σ : ℂ ≃+* ℂ) y, W.triplet_structure y (σ.symm.toRingHom.comp ε) →
    structure_special_element_closure_congruence C σ M ∧ ∀ a ∈ S, W.compatible_data σ M 1 a a) : ∃ y, W.triplet_structure y ε := by
  obtain ⟨σ, y, u⟩ := A.sigma_mu_in_BX ε l o
  obtain ⟨y', w, m, c⟩ := (h σ y u).1.at o.1 u.lift_zero_mem
  exact ⟨y', fun a => σ.apply_symm_apply (ε a) ▸ (h σ y u).2 a a.2 y y' w _ m c (u a)⟩
theorem divisibility_extension_to_join {ε : S →+* ℂ} (h : W.triplet_structure y ε) : ∃ ε' : ↥(S ⊔ ring_hom_agreement_on_vanishing_elements W.F O) →+* ℂ, ∀ y', W.triplet_structure y' ε → W.triplet_structure y' ε' := by
  have k := exists_shift_adjusting h.lift_zero_mem (sup_le h.le (integral_closure_le_of_mem (O := O) fun c _ => (A.equiv_algebraMap h.lift_zero_mem c).lift_zero_mem))
  refine ⟨_, fun y' h' => .height_sup_le_bounded_arithmetic_instances_3 (((k.lift_zmod_equidistribution_approximation _).is_lift_unique h).symm ▸ h') fun ⟨_, c, m, rfl⟩ => ?_⟩
  exact (A.equiv_algebraMap h.lift_zero_mem c).is_lift_unique (k.lift_zmod_equidistribution_approximation le_sup_right ⟨_, c, m, rfl⟩) ▸ A.equiv_algebraMap h'.lift_zero_mem c
theorem divisibility_uniqueness_up_to_group_action {ε : S →+* ℂ} (lv : chain_threshold_structure M) (l : S ≤ W.OpSubgroupStructure M) (f : W.B O M (W.i j) ≤ S ⊔ ring_hom_agreement_on_vanishing_elements W.F O) (h : W.triplet_structure y ε) :
    W.triplet_structure y' ε ↔ ∃ γ ∈ D.tag_of M, y' = almost_complex_lattice_automorphic.multiplicative_action_instance γ y := by
  obtain ⟨ε', k⟩ := A.divisibility_extension_to_join (O := ⊤) h
  exact ⟨fun h' => A.sep M _ _ y y' lv (A.zeta_one_nonzero j) ((k y h).lift_zmod_equidistribution_approximation (bounded_top_le_valuation.trans (valuation_sup_bound_valuation_subring_equivalence f))) ((k y' h').lift_zmod_equidistribution_approximation _),
    fun ⟨γ, m, e⟩ a => e ▸ A.relation_preserved_under_gamma_action m (l a.2) (h a)⟩
end main_axioms_valuation_subring_equivalence
end arithmetic_data_bundle_integral_extension_automorphism

theorem scaled_y0 : embedding_existence_property := fun D C s K W l H N A j => by
  haveI := A.fin.1
  refine ⟨fun O M S ε => A.sigma_mu_in_BX ε, fun ε => ⟨⟨fun ⟨y, h⟩ b a e => (h b).is_lift_unique (e ▸ A.relation_kappa_a h.lift_zero_mem a), fun h => A.pt_continuous_at_cd ε le_rfl
    (A.valuation_sandwich (trivial_valuation_of_nonzero (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) three_is_positive_and_divisible_by_three le_rfl le_sup_left) fun σ y u => ?_⟩, fun y y' =>
      A.divisibility_uniqueness_up_to_group_action three_is_positive_and_divisible_by_three (A.S_le_of_three_dvd_M dvd_rfl) ((A.p_adic_norm_formula _).trans A.Z_bounded_by_S_join_finite_range_eventually_constant)⟩, fun V M S ε r => ⟨fun h => A.pt_continuous_at_cd ε r.le r.cocycle_ray_open fun σ y u => ?_,
    fun y y' => A.divisibility_uniqueness_up_to_group_action r.cocycle_ray_open.1 r.cocycle_ray_open.2.1 r.full⟩⟩
  · have k : stabilizer_of_coloring K σ := commuting_ad_eigenvalue_action fun a => (σ.symm_apply_eq.1 ((u ⟨_, A.kappa_in_S_j a⟩).is_lift_unique (A.relation_kappa_a u.lift_zero_mem a))).symm.trans (h _ a rfl)
    exact ⟨A.modular_triple_existence k, fun a => A.unit_divides_all_in_localization k three_is_positive_and_divisible_by_three⟩
  · have k : W.eigenframe_def S σ := fun c m => (σ.symm_apply_eq.1 ((u ⟨_, m⟩).is_lift_unique (A.equiv_algebraMap u.lift_zero_mem c))).symm.trans (h _ c rfl)
    exact ⟨(r.lift_commute_and_matrix_identity σ).1 k, (r.lift_commute_and_matrix_identity σ).2 (.inl k)⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism
