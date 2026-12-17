import Proofs.galois_integral_extension
import Proofs.integral_closure_localization
import Proofs.linear_combination_lie

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open Subring (inclusion closure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {y y' : vec_2 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : sq_matrix D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : transcendental_witness p} {H : frobenius_lift_framework.graded_structure s.N l}
section
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
theorem etale_composition_padic_valuation_ring {f : R →+* R'} {g : R' →+* R''} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale :=
  RingHom.Etale.stableUnderComposition f g a b
theorem krull_intersection_zero (h : IsHausdorff (Ideal.span {(p : R)}) R) {a : R} (f : ∀ k, (p : R) ^ k ∣ a) : a = 0 := h.haus a fun k => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact f k
theorem solution_map_along_ring_hom {n : ℕ} {P : evaluation_subspace.subspace_data_structure R s.N n} {𝒬} {φ : R →+* R'} {g} (h : evaluation_subspace.matroid_isomorphism P 𝒬 φ g) (η : R' →+* R'') :
    evaluation_subspace.matroid_isomorphism P 𝒬 (η.comp φ) (g.map η) := by
  refine ⟨⟨h.1.1.map η.mapMatrix, fun x => (evaluation_subspace.P.circulant_intertwining_ring_hom_map (c' := fun i => (s.L.c i).map Int.cast) h.1.2.1 η x).trans ?_, ?_⟩, fun Q m => ?_⟩
  · congr 1; ext; simp [evaluation_subspace.ad_equivariance, ad, Matrix.sum_apply]
  · have := congrArg (·.map η) h.1.2.2
    simp only [Matrix.map_mul, evaluation_subspace.P.map_compat_evaluation_lift_propagation, evaluation_subspace.subspace_data_structure.ad, evaluation_subspace.P.linear_combination_commutes_with_ring_map_evaluation_lift_propagation] at this
    exact this
  · rw [← MvPolynomial.map_map, ← h.2 Q m, evaluation_subspace.block_extract_lower_right, evaluation_subspace.block_extract_lower_right, eval₂_comp_left]
    congr 1
    · exact Subsingleton.elim _ _
    · funext i; simp [mulVec, dotProduct]
theorem height_inv_le {n : ℕ} {P : evaluation_subspace.subspace_data_structure R N n} (ok : P.base_change_data) (u : IsUnit (2 : R)) : ∃ r : Matrix (Fin N) (Fin n) R, P.l * r = 1 := by
  have hh : evaluation_subspace.ad_equivariance P.c P.h *ᵥ P.h = 0 := funext fun k => u.mul_right_eq_zero.1 (by
    have e : (evaluation_subspace.ad_equivariance P.c P.h *ᵥ P.h) k = ∑ j, ∑ i, P.h i * P.c i k j * P.h j := by
      simp [evaluation_subspace.ad_equivariance, mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [two_mul, e]
    nth_rw 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring)
  have log_house : P.l *ᵥ P.h = 0 := by rw [← neg_eq_zero, ← neg_mulVec, ← ok.to_onnf_abbrev.2, ← mulVec_mulVec, hh, mulVec_zero]
  refine ⟨of fun a i => P.d i (P.h a) - (P.Γ i *ᵥ P.h) a, Matrix.ext fun b i => ?_⟩
  have k : (P.d i ∘ P.l b + P.l b ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.global_lift_condition i b
  have e := congrArg (P.d i) (congrFun log_house b)
  rw [add_dotProduct, ← dotProduct_mulVec] at k
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Pi.zero_apply, map_zero,
    Function.comp_apply, mul_comm (P.h _) (P.d i _)] at e k
  simp only [Matrix.mul_apply, of_apply, mul_sub, Finset.sum_sub_distrib, mulVec, dotProduct, one_apply, eq_comm (a := b)]
  split_ifs at k ⊢ <;> linear_combination e - k
end
def embed_single_slice (S : Subring W.F) (f : W.F →+* W.F) : S ≃+* S.map f := S.equivMapOfInjective f f.injective
theorem subring_equiv_map_symm_apply {f : W.F →+* W.F} (a : S.map f) : f ((embed_single_slice S f).symm a) = a := congrArg Subtype.val ((embed_single_slice S f).apply_symm_apply a)
theorem etale_inclusion_criterion {f : W.F →+* W.F} {φ : S →+* T} (h : ∀ a, (φ a).1 = f a) (e : S.map f ≤ T) (t : φ.Etale) : (inclusion e).Etale := by
  rw [show inclusion e = φ.comp (embed_single_slice S f).symm.toRingHom from RingHom.ext fun a => Subtype.ext ((h _).trans (subring_equiv_map_symm_apply a)).symm]
  exact etale_composition_padic_valuation_ring (.of_bijective (embed_single_slice S f).symm.bijective) t

theorem coprime_product_transitivity {n : ℕ} {a b c : sq_matrix n ℤ} (h : congruent_mod_n M (a * b) 1) (h' : congruent_mod_n M (b * c) 1) : congruent_mod_n M a c := by
  have := relation_M_transitive (relation_M_symmetric (relation_M_multiplicative (congruent_mod_N_refl (A := a)) h')) (mul_assoc a b c ▸ relation_M_multiplicative h (congruent_mod_N_refl (A := c)))
  rwa [mul_one, one_mul] at this
theorem inverse_twist_relation (h : C.is_Galois_equivariant_pair σ y y' u) (m : 0 < M) : ∃ u', C.is_Galois_equivariant_pair σ.symm y' y u' ∧ congruent_mod_n M (u' M * u M) 1 ∧ congruent_mod_n M (u M * u' M) 1 := by
  obtain ⟨u', a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w, -, c⟩ := C.inv _ _ _ _ a
  exact ⟨u', a, b M m, relation_M_transitive (relation_M_multiplicative (relation_M_symmetric (coprime_product_transitivity (c M m) (b M m))) congruent_mod_N_refl) (c M m)⟩
theorem transformed_relation_unit_exists (co_exp_ad_eq_xi : period_axiom) (k : multiplier_structure D D d α) (h : C.is_Galois_equivariant_pair σ y y' u) (e : M' * d ^ 2 ∣ M) (L : chain_threshold_structure M') (m : 0 < M) (c : congruent_mod_n M (u M) 1) :
    ∃ u', C.is_Galois_equivariant_pair σ (transpose_2 α y) (transpose_2 α y') u' ∧ canonical_submodule_pair u u' α α ∧ congruent_mod_n M' (u' M') 1 := by
  obtain ⟨B, hB⟩ := (iff_integral_extension_automorphism.1 k).2.2.2.2.1
  have := relation_M_multiplicative (congruent_mod_N_refl (A := B)) (relation_M_symmetric (relation_M_transitive (lift_matches_truncation h m e) (approx_cong_of_dvd e c)))
  exact (co_exp_ad_eq_xi D C σ d α y y' u k h).2.2 α B B 1 M' k hB hB L congruent_mod_N_refl (by rwa [one_mul, ← mul_one B, mul_assoc, one_mul])
theorem is_algebraic_over_q (c : algebraic_closure_Q_in_C) : IsAlgebraic ℚ c.1 := mem_algebraicClosure_iff.1 c.2
theorem symm_approximation_and_galois_equivariance (h : direct_sum_decomposition V σ) : direct_sum_decomposition V σ.symm := fun x a => by
  rw [← h (σ.symm x) (a.algHom σ.symm.toRingHom.toRatAlgHom), σ.apply_symm_apply]
theorem trans_approximation_and_galois_equivariance {τ} (h : direct_sum_decomposition V σ) (h' : direct_sum_decomposition V τ) : direct_sum_decomposition V (σ.trans τ) := fun x a =>
  (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
variable (W σ M) in
def PerfectoidData : Subring W.F := ⨅ (Ψ : W.F ≃+* W.F) (_ : ∃ y y' u, C.is_Galois_equivariant_pair σ y y' u ∧ congruent_mod_n M (u M) 1 ∧ W.group_action_on_matroid σ u Ψ), Ψ.toRingHom.eqLocus (.id _)
theorem mem_invariant_subring_iff : a ∈ PerfectoidData W M σ ↔ ∀ Ψ y y' u, C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) 1 → W.group_action_on_matroid σ u Ψ → Ψ a = a := by
  simp only [PerfectoidData, Subring.mem_iInf, forall_exists_index, and_imp]; rfl
theorem inv_mem_invariant_subring (h : a ∈ PerfectoidData W M σ) : a⁻¹ ∈ PerfectoidData W M σ := mem_invariant_subring_iff.2 fun Ψ y y' u b c e => by rw [map_inv₀, mem_invariant_subring_iff.1 h Ψ y y' u b c e]
theorem approx (P : W.valuation_subring_properties N v) (k : ℕ) : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ^ k ∈ v.V := by
  induction k with
  | zero => exact fun a _ h => ⟨0, by simpa using h⟩
  | succ k ih =>
    intro a m h
    obtain ⟨z, e⟩ := P.pr.2.2.2 a m h
    obtain ⟨w, e⟩ := ih _ (div_mem (sub_mem m (intCast_mem _ z)) (natCast_mem _ p)) e
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
    exact ⟨z + p * w, by convert e using 1; push_cast; field_simp; ring⟩
theorem extension_criterion (o : W.growth_bound_structure O M i S) (ST : S ≤ T) (main_structural_property : T ≤ W.OpSubgroupStructure M) (weight_support_set : b ∈ W.OpSubgroupStructure M) (g_at_base : b ≠ 0) (h_nat_sum_eq : b ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (S ⊔ ring_hom_agreement_on_vanishing_elements W.F O))
    (gi : b⁻¹ ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (T ⊔ ring_hom_agreement_on_vanishing_elements W.F O)) (hT : ∀ U, W.integral_closure_subring_valuation_subring_equivalence_2 (S ⊔ ring_hom_agreement_on_vanishing_elements W.F O) ≤ U → b⁻¹ ∈ U → T ≤ U) : W.growth_bound_structure O M i T := by
  obtain ⟨L, -, h, hL, h0, hi, hn⟩ := o
  have hI : h ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z O i) := let ⟨n, e⟩ := hn 1 (one_mem _); mem_integral_closure_iff_is_integral_valuation_subring_equivalence.2 (.of_pow n.succ_pos (mem_integral_closure_iff_is_integral_valuation_subring_equivalence.1 (mul_one (h ^ _) ▸ e)))
  have choice_q_H_pi_bound := integral_closure_le_adjoin_valuation_subring_equivalence hI (sup_le (fun a m => let ⟨n, e⟩ := hn a m; ⟨n + 1, e⟩) ((le_sup_left.trans subset_integral_closure).trans (subring_le_integral_closure_integral_extension_automorphism hI)))
  obtain ⟨m, hm⟩ := choice_q_H_pi_bound h_nat_sum_eq
  have h1 := mul_mem hI hm
  have hi' := integral_closure_monotone_of_subset (sup_le_sup_right ST _) hi
  refine ⟨L, main_structural_property, _, mul_mem hL (mul_mem (pow_mem hL m) weight_support_set), mul_ne_zero h0 (mul_ne_zero (pow_ne_zero _ h0) g_at_base), by
    rw [mul_inv, mul_inv, ← inv_pow]; exact mul_mem hi' (mul_mem (pow_mem hi' m) gi), fun a t => ?_⟩
  obtain ⟨n, e⟩ := hT (alpha_mul_w_zero _ _ h1) (choice_q_H_pi_bound.trans (localization_le_of_inverse_in hI h0 (subring_le_integral_closure_integral_extension_automorphism h1) ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ h0]⟩))
    ⟨1, by rw [pow_one, ← mul_assoc, mul_inv_cancel_right₀ g_at_base]; exact mul_mem hI (pow_mem hI m)⟩ t
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem h1 e⟩
theorem valuation_comap_le (e : W.F →+* W.F) (c : ∀ a ∈ ring_hom_agreement_on_vanishing_elements W.F O, e a ∈ ring_hom_agreement_on_vanishing_elements W.F O) (f : ∀ i l, e (W.f i l) = W.f i l) (h : a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z O i)) :
    e a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z O i) := integral_closure_ring_hom_image e (Z_O_i_le_S (S := (W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z O i)).comap e) (fun a m => subset_integral_closure (le_sup_left (a := ring_hom_agreement_on_vanishing_elements _ _) (c a m)))
      fun l => Subring.mem_comap.2 (subset_integral_closure ((f i l).symm ▸ f_i_l_in_Z_O_i l))) h
theorem automorphism_preserves_valuation_ring_membership (t : W.group_action_on_matroid σ u Ψ) (h : direct_sum_decomposition V σ) : ∀ a ∈ ring_hom_agreement_on_vanishing_elements W.F V.toSubring, Ψ a ∈ ring_hom_agreement_on_vanishing_elements W.F V.toSubring ∧ Ψ.symm a ∈ ring_hom_agreement_on_vanishing_elements W.F V.toSubring := by
  intro a n
  obtain ⟨c, m, rfl⟩ := mem_span_iff_algebra_map.1 n
  refine ⟨t.cs c (e_is_idempotent σ c) rfl ▸ coeq_mem_span ((h _ (is_algebraic_over_q c)).2 m), ?_⟩
  rw [← t.cs (e_is_idempotent σ.symm c) c (σ.apply_symm_apply _).symm, Ψ.symm_apply_apply]
  exact coeq_mem_span ((symm_approximation_and_galois_equivariance h _ (is_algebraic_over_q c)).2 m)

variable (A : W.main_axioms_valuation_subring_equivalence H N)
include A
theorem elements_of_K_are_algebraic {a : ℂ} (h : a ∈ K) : IsAlgebraic ℚ a := have := A.fin.1; (Algebra.IsAlgebraic.isAlgebraic (⟨a, h⟩ : K)).algHom K.val
theorem valuation_condition_from_valuation_data (P : W.valuation_subring_properties N v) (h : direct_sum_decomposition v.V σ) : stabilizer_of_coloring K σ := by
  have : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m n => sub_eq_zero.1 (congrArg Subtype.val (krull_intersection_zero (R := v.V) (p := p) P.pr.2.2.1.toIsHausdorff
    (a := ⟨_, sub_mem ((h _ (elements_of_K_are_algebraic A m)).2 n) n⟩) fun k => by
      obtain ⟨z, e⟩ := approx P k a m n
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      exact ⟨⟨_, sub_mem ((h _ (elements_of_K_are_algebraic A (div_mem (sub_mem m (intCast_mem _ z)) (pow_mem (natCast_mem _ p) k)))).2 e) e⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (this a m) fun n => inv_injective ((map_inv₀ σ a).symm.trans (this _ (inv_mem m) n))
theorem valuation_condition_from_subring_inclusion (e : W.S j ≤ S) (h : W.eigenframe_def S σ) : stabilizer_of_coloring K σ := fun a m => by
  have := A.fin.1
  have : NumberField K := {}
  have q : ∀ b : 𝓞 K, σ (b : K) = (b : K) := fun b => let ⟨c, x, _, z⟩ := A.entropy_bound_function b; x ▸ h c (z ▸ e (A.kappa_in_S_j b))
  obtain ⟨b, c, -, x⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = ((b : K) : ℂ) / (c : K) from (congrArg Subtype.val x).symm, map_div₀, q, q]
theorem modular_triple_existence (h : stabilizer_of_coloring K σ) (m : y ∈ D.X) : ∃ y' u, C.is_Galois_equivariant_pair σ y y' u ∧ congruent_mod_n 3 (u 3) 1 := (C.ex 3 σ three_is_positive_and_divisible_by_three.1 three_is_positive_and_divisible_by_three.2 (h _ A.fin.2.1)).1 y m
theorem automorphism_fixes_kappa_image (h : stabilizer_of_coloring K σ) (t : W.group_action_on_matroid σ u Ψ) (a : 𝓞 K) : Ψ (W.κ a) = W.κ a := by
  obtain ⟨c, x, -, z⟩ := A.entropy_bound_function a
  rw [z]; exact t.cs c c (by rw [x, h _ (a : K).2])
theorem ring_hom_agreement_on_S_j (h : stabilizer_of_coloring K σ) (t : W.group_action_on_matroid σ u Ψ) : W.S j ≤ Ψ.toRingHom.eqLocus (.id _) :=
  A.s_le_t_pow.2 ⟨⟨automorphism_fixes_kappa_image A h t, t.fx _⟩, (map_inv₀ Ψ _).trans (congrArg _ (map_natCast Ψ N)), (map_inv₀ Ψ _).trans (congrArg _
    (eval2_mv_poly_in_S (S := Ψ.toRingHom.eqLocus (.id _)) (automorphism_fixes_kappa_image A h t) (t.fx _) _))⟩
theorem conjugate_subalgebra_exists (h : stabilizer_of_coloring K σ) (L : chain_threshold_structure M) (m : a ∈ W.OpSubgroupStructure M) (r : a ∈ PerfectoidData W M σ) : W.compatible_data σ M 1 a a := fun y y' u z k c e => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u h k
  have := (t.lv M L a).2 m y y' u z k congruent_mod_N_refl e
  rwa [mem_invariant_subring_iff.1 r Ψ y y' u k c t] at this
theorem valuation_ring_membership_from_relation (L : chain_threshold_structure M) (m : a ∈ W.OpSubgroupStructure M) (r : W.compatible_data σ M 1 a a) : a ∈ PerfectoidData W M σ := mem_invariant_subring_iff.2 fun Ψ y y' u k c t => by
  obtain ⟨b, rfl⟩ := Ψ.surjective a
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => ?_)
  obtain ⟨x', w, k', c'⟩ := C_relation_eval_divisibility k L.1 L.2 e.1
  exact σ.injective ((r x x' w z k' (relation_M_transitive c' c) e).is_lift_unique ((t.lv M L b).2 ((t.lv M L b).1.1 m) x x' w z' k' c' e'))
variable (P : W.valuation_subring_properties N v)
include P
theorem valuation_condition_from_disjunction (e : W.S j ≤ S) (h : W.eigenframe_def S σ ∨ direct_sum_decomposition v.V σ) : stabilizer_of_coloring K σ := h.elim (valuation_condition_from_subring_inclusion A e) (valuation_condition_from_valuation_data A P)
theorem extension_of_valuation_along_etale_inclusion (r : W.valuation_subring_data_valuation_subring_equivalence v.V M j S) (ST : S ≤ T) (etale_and_subring : (inclusion ST).Etale) (o : W.growth_bound_structure v.V.toSubring M (W.i j) T)
    (g : ∀ σ, W.eigenframe_def T σ ∨ direct_sum_decomposition v.V σ → S ≤ PerfectoidData W M σ → T ≤ PerfectoidData W M σ) : W.valuation_subring_data_valuation_subring_equivalence v.V M j T :=
  ⟨r.le.trans ST, etale_composition_padic_valuation_ring r.etale_and_subring etale_and_subring, r.full.trans (sup_le_sup_right ST _), o, fun σ => ⟨fun h => (r.lift_commute_and_matrix_identity σ).1 fun c m => h c (ST m),
    fun h _ m => conjugate_subalgebra_exists A (valuation_condition_from_disjunction A P (r.le.trans ST) h) o.1 (o.2.1 m) (g σ h (fun a n => valuation_ring_membership_from_relation A o.1 (r.cocycle_ray_open.2.1 n)
      ((r.lift_commute_and_matrix_identity σ).2 (h.imp_left fun h c m => h c (ST m)) a n)) m)⟩⟩
theorem valuation_datum_localization (r : W.valuation_subring_data_valuation_subring_equivalence v.V M j S) (m : b ∈ S) (n : b ≠ 0) : W.valuation_subring_data_valuation_subring_equivalence v.V M j (alpha_mul_w_zero S b m) :=
  extension_of_valuation_along_etale_inclusion A P r (subring_le_integral_closure_integral_extension_automorphism m) (localization_inclusion_etale m n rfl _) (extension_criterion r.cocycle_ray_open (subring_le_integral_closure_integral_extension_automorphism m) (localization_le_of_inverse_in m n r.cocycle_ray_open.2.1 (fixed_field_inv_closed (r.cocycle_ray_open.2.1 m))) (r.cocycle_ray_open.2.1 m) n
    (subset_integral_closure (le_sup_left (a := S) m)) (subset_integral_closure (le_sup_left (a := alpha_mul_w_zero S b m) (inverse_in_integral_closure m))) fun _ e i => localization_le_of_inverse_in m n ((le_sup_left.trans subset_integral_closure).trans e) i)
    fun _ _ e => localization_le_of_inverse_in m n e (inv_mem_invariant_subring (e m))
omit A in
theorem valuation_of_N_is_trivial : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := v.V) ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_left 3))
  exact (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left
    fun h => v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right h))))
theorem valuation_datum_for_subring_Sj : W.valuation_subring_data_valuation_subring_equivalence v.V 3 j (W.S j) :=
  ⟨le_rfl, .of_bijective Function.bijective_id, (P.p_adic_norm_formula _).trans A.Z_bounded_by_S_join_finite_range_eventually_constant, ⟨three_is_positive_and_divisible_by_three, A.S_le_of_three_dvd_M dvd_rfl, _, A.S_le_of_three_dvd_M dvd_rfl (A.h_in_S_j j), (A.gen j).2.1,
    subset_integral_closure (le_sup_left (a := W.S j) (A.s_le_t_pow.1 le_rfl).2.2), fun a m => by
      obtain ⟨n, e⟩ := (le_sup_left.trans (A.S_join_F_valuation_subring_via_vanishing_invariant v.V (valuation_of_N_is_trivial P)).le) m
      exact ⟨n, by rw [pow_succ', mul_assoc]; exact subset_integral_closure (mul_mem (A.h_i_j_one_in_Z v.V) e)⟩⟩,
  fun σ => ⟨fun h => let ⟨y, m, _⟩ := A.den ∅; ⟨y, modular_triple_existence A (valuation_condition_from_subring_inclusion A le_rfl h) m⟩, fun h _ m => conjugate_subalgebra_exists A (valuation_condition_from_disjunction A P le_rfl h) three_is_positive_and_divisible_by_three
    (A.S_le_of_three_dvd_M dvd_rfl m) (mem_invariant_subring_iff.2 fun _ _ _ _ _ _ t => ring_hom_agreement_on_S_j A (valuation_condition_from_disjunction A P le_rfl h) t m)⟩⟩
end almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
