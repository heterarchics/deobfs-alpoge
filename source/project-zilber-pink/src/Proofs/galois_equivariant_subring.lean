import Proofs.galois_integral_extension
import Proofs.integral_closure_localization
import Proofs.derivation_vanishing_transfer
import Proofs.linear_combination_lie

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_transfer_character_space
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded Subring arithmetic_data_bundle_integral_extension_automorphism existence_large_set
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} (W : arithmetic_data_bundle_integral_extension_automorphism D C s K) {p : ℕ} (v : transcendental_witness p) (j : Fin W.n) (𝓗 : Set (sq_matrix D.n ℚ))

def projector_pair_structure (Ψ : W.F ≃+* W.F) (β β' : sq_matrix D.n ℚ) : Prop := ∃ σ y y' u u', direct_sum_decomposition v.V σ ∧ C.is_Galois_equivariant_pair σ y y' u ∧ C.is_Galois_equivariant_pair σ (transpose_2 β y) (transpose_2 β' y') u' ∧
  canonical_submodule_pair u u' β β' ∧ W.group_action_on_matroid σ u Ψ
def symmetric_pair_matrix : Subring (𝓗 → W.F) where
  carrier := {q | ∀ Ψ (β β' : 𝓗), projector_pair_structure W v Ψ β β' → Ψ (q β) = q β'}
  mul_mem' := fun u w Ψ β β' h => (map_mul Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  one_mem' := fun Ψ _ _ _ => map_one Ψ
  add_mem' := fun u w Ψ β β' h => (map_add Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  zero_mem' := fun Ψ _ _ _ => map_zero Ψ
  neg_mem' := fun u Ψ β β' h => (map_neg Ψ _).trans (congrArg _ (u Ψ β β' h))
def restricted_subring_def : Subring (𝓗 → W.F) := symmetric_pair_matrix W v 𝓗 ⊓ ⨅ β, (W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤)).comap (Pi.evalRingHom _ β)
variable {W v j 𝓗} {σ : ℂ ≃+* ℂ} {x x' y y' : vec_2 D.n ℝ} {u w : ℕ → sq_matrix D.n ℤ} {Ψ : W.F ≃+* W.F} {a a' : W.F} {M M' d e : ℕ}
  {α α' : sq_matrix D.n ℚ} {β β' : 𝓗} {γ : gl_int D.n} {q : 𝓗 → W.F} {j' : Fin W.n} {z : ℂ}
theorem mem_restricted_subring_iff : q ∈ restricted_subring_def W v j 𝓗 ↔ q ∈ symmetric_pair_matrix W v 𝓗 ∧ ∀ β, q β ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤) := and_congr_right' mem_iInf
theorem mem_fixed_subring_iff_derivation_transfer_character_space : z ∈ fixed_subring_complex v ↔ ∀ σ, direct_sum_decomposition v.V σ → σ z = z := by simp [fixed_subring_complex, mem_iInf]
variable (W v) in
def fixed_subfield_def : Subfield W.F := { ring_hom_agreement_on_vanishing_elements W.F (fixed_subring_complex v) with
  inv_mem' := fun _ ⟨c, m, e⟩ => ⟨c⁻¹, mem_fixed_subring_iff_derivation_transfer_character_space.2 fun σ h => (map_inv₀ σ _).trans (congrArg _ (mem_fixed_subring_iff_derivation_transfer_character_space.1 m σ h)), e ▸ map_inv₀ _ c⟩ }
theorem divisibility_transfer_derivation_transfer_character_space (h : C.is_Galois_equivariant_pair σ x x' w) (h' : C.is_Galois_equivariant_pair σ y y' u) (c : congruent_mod_n M (w M) (u M)) (m : 0 < M) (l : M' ∣ M) : congruent_mod_n M' (w M') (u M') :=
  relation_M_transitive (lift_matches_truncation h m l) (relation_M_transitive (approx_cong_of_dvd l c) (relation_M_symmetric (lift_matches_truncation h' m l)))
theorem integral_element_is_algebraic_derivation_transfer_character_space {O} (m : a ∈ ring_hom_agreement_on_vanishing_elements W.F O) : IsAlgebraic ℤ a := let ⟨c, _, e⟩ := m; e ▸ (element_is_algebraic_over_integers c).algHom (algebraMap algebraic_closure_Q_in_C W.F).toIntAlgHom
theorem stab_implies_membership (t : Stab v C e 𝓗) (h : projector_pair_structure W v Ψ β α') : α' ∈ 𝓗 := let ⟨σ, _, _, _, _, a, b, c, d, _⟩ := h; (t _ β.2).2.2 σ _ _ _ _ _ _ a b c d
theorem derivation_all_vars_under_relation {r : vec_2 D.n ℚ} (h : D.embed_right_real y *ᵥ (Rat.cast ∘ r) = 0) : transfer_structure_congruence.spectral_sl2_analytic D y r := Complex.ofReal_injective.comp_left (by
  have := evaluation_subspace.P.ring_hom_map_matVec_mul Complex.ofRealHom (ad D.L ℝ y) (int_to_rat_coe r)
  rw [evaluation_subspace.P.map_ad_map] at this
  exact this.trans (h.trans (funext fun _ => rfl)))

variable {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} (A : W.main_axioms_valuation_subring_equivalence H N)
include A
theorem indicator_function_unfold (t : W.group_action_on_matroid σ u Ψ) (m : C.is_Galois_equivariant_pair σ y y' u) (k : chain_threshold_structure M) (h : W.compatible_data σ M (u M) a a') : Ψ a = a' := by
  obtain ⟨b, rfl⟩ := Ψ.surjective a'
  obtain ⟨M', k', n⟩ := A.compatible_structure_canonical_family b
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => σ.injective ?_)
  have o := mul_pos k.1 k'.1
  obtain ⟨x', w, g, c⟩ := C_relation_eval_divisibility m o (k.2.mul_right _) e.1
  exact (h _ _ _ _ g (divisibility_transfer_derivation_transfer_character_space g m c o (dvd_mul_right _ _)) e).is_lift_unique ((t.lv M' k' b).2 n _ _ _ _ g (divisibility_transfer_derivation_transfer_character_space g m c o (dvd_mul_left _ _)) e')
theorem psi_equality_under_galois (co_exp_ad_eq_xi : period_axiom) (k : multiplier_structure D D d α) (k' : multiplier_structure D D d α') (m : projector_pair_structure W v Ψ α α') (h : ∀ σ x x' w w' z, direct_sum_decomposition v.V σ → C.is_Galois_equivariant_pair σ x x' w →
    C.is_Galois_equivariant_pair σ (transpose_2 α x) (transpose_2 α' x') w' → canonical_submodule_pair w w' α α' → W.set_indicator_representation x a z → W.set_indicator_representation x' a' (σ z)) : Ψ a = a' := by
  obtain ⟨σ, y, y', u, u', c, m, m', g, t⟩ := m
  have o : 0 < 3 * d ^ 2 := by have := k.1; positivity
  refine indicator_function_unfold A t m ⟨o, dvd_mul_right _ _⟩ fun x x' w z n b => ?_
  obtain ⟨E, e⟩ := (iff_integral_extension_automorphism.1 k).2.2.2.2.1
  obtain ⟨E', e'⟩ := (iff_integral_extension_automorphism.1 k').2.2.2.2.1
  obtain ⟨w', n', g', -⟩ := (co_exp_ad_eq_xi D C σ d α x x' w k n).2.2 α' E E' (u' _) 3 k' e e' three_is_positive_and_divisible_by_three (relation_M_transitive (relation_M_symmetric (lift_matches_truncation m' o (dvd_mul_right _ _)))
    (C.wf _ _ _ _ m').2.2.1) (relation_M_transitive (((co_exp_ad_eq_xi D C σ d α y y' u k m).2.1 _ _ _ _ m' g).2.2.2 E E' e e' _ o) (relation_M_multiplicative congruent_mod_N_refl (relation_M_symmetric b)))
  exact h σ x x' w w' z c n n' g'
theorem psi_fixes_generator_set (f : stabilizer_of_coloring K σ) (t : W.group_action_on_matroid σ u Ψ) : ∀ a ∈ W.S j, Ψ a = a := by
  have k : ∀ a, W.κ a ∈ Ψ.toRingHom.eqLocus (.id _) := fun a => let ⟨c, e, _, u⟩ := A.entropy_bound_function a
    u ▸ t.cs c c (e ▸ (f _ (a : K).2).symm)
  exact (A.s_le_t_pow (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨k, t.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ (eval2_mv_poly_in_S k (t.fx _) _))⟩
theorem existence_of_trivial_psi (k : multiplier_structure D D d α) (m : γ ∈ D.tag_of 3) : ∃ Ψ, projector_pair_structure W v Ψ α (map_int_to_rat γ.1 * α) ∧ ∀ a, Ψ a = a := by
  obtain ⟨y, n, -⟩ := A.den ∅
  have g := action_element_satisfies_C_relation (C := C) (one_mem _) n
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
  obtain ⟨E, e⟩ := (iff_integral_extension_automorphism.1 k).2.2.2.2.1
  refine ⟨Ψ, ⟨_, _, _, _, fun _ => γ.1, fun _ _ => Iff.rfl, g, ?_, ⟨d, E, γ.1 * E, k.1, e, (mul_integral_extension_automorphism_2 _ _).trans (by rw [e, mul_smul_comm]),
    fun _ _ => by simpa using congruent_mod_N_refl⟩, t⟩, fun a => ?_⟩
  · rw [gl_rep_one, hom_composition_action, hom_group_action_equiv]; exact action_element_satisfies_C_relation m (action_preserves_X_integral_extension_automorphism k n)
  obtain ⟨M, o, i⟩ := A.compatible_structure_canonical_family a
  refine indicator_function_unfold A t g o fun x x' w z n b h => ?_
  obtain ⟨δ, f, rfl, c⟩ := (C.one x h.1 _ _).1 n
  exact A.relation_preserved_under_gamma_action (mem_set_iff_norm_and_coprime.2 ⟨(mem_set_iff_norm_and_coprime.1 f).1, relation_M_transitive (relation_M_symmetric (c M o.1)) b⟩) i h
theorem exists_index_below_level (m : x ∈ D.X) : ∃ j, W.S j ≤ W.L x := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨T, t, n'⟩ := (C.base 3 three_pos dvd_rfl).1.model.Z_F_family x m
  have i0 := ((A.reg x m i).1 n).1
  obtain ⟨a, k, b, e⟩ := A.block_to_move_alt T t i i0
  have triangular_action_conditions : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have f : ∀ P, eval₂ W.κ (W.f i) P ∈ W.L x := eval2_mv_poly_in_S (fun a => (A.relation_kappa_a m a).lift_zero_mem) fun l => (A.theta_ratio_membership m n l).lift_zero_mem
  by_contra! h
  have z : ∀ j, W.ev x ⟨_, f (W.U j)⟩ = 0 := fun j => by_contra fun o => h j (A.pS_one_equals_S.ge.trans (A.pS_alpha_le_S positive_d i0
    (fun a => (A.relation_kappa_a m a).lift_zero_mem) (A.action_preserves_membership (cong_app_nat m N) triangular_action_conditions).lift_zero_mem (fun l => (A.theta_ratio_membership m n l).lift_zero_mem) (A.action_preserves_membership (rel_exists_ev m _) o).lift_zero_mem))
  have g : W.set_indicator_representation x (∏ l ∈ T, W.f i l) (∏ l ∈ T, C.θ 3 x l / C.θ 3 x i) :=
    Finset.prod_hom_rel (r := W.set_indicator_representation x) (cong_app_one m) fun l _ _ h => (A.theta_ratio_membership m n l).mul h
  have := (e ▸ ((cong_app_nat m N).pow a).mul (g.pow k)).is_lift_unique (cong_app_finset_sum m _ fun j _ => eval₂_mul W.κ _ ▸ (rel_exists_ev m ⟨_, f (b j)⟩).mul (rel_exists_ev m ⟨_, f (W.U j)⟩))
  simp only [z, mul_zero, Finset.sum_const_zero, Finset.prod_div_distrib, Finset.prod_const] at this
  exact mul_ne_zero (pow_ne_zero _ triangular_action_conditions) (pow_ne_zero _ (div_ne_zero n' (pow_ne_zero _ n))) this
theorem nonzero_witness_exists (k : multiplier_structure D D d α) (m : y ∈ D.X) (l : W.S j ≤ W.L y) (l' : W.S j' ≤ W.L (transpose_2 α y)) : ∃ z ≠ 0, W.set_indicator_representation y (W.h (W.i j) j' α) z := by
  obtain ⟨e, u⟩ := A.h_alpha_formula k (W.i j) j'
  obtain ⟨a, b⟩ := (A.val d α k (W.i j) (W.i j')).2 y m
  have n := A.theta_nonzero_divisibility_equivariance m l
  have g := rel_exists_ev (action_preserves_X_integral_extension_automorphism k m) ⟨_, l' (A.h_in_S_j j')⟩
  exact ⟨_, mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.theta_nonzero_divisibility_equivariance g.1 l') (mul_ne_zero (pow_ne_zero _ a) n)))
    (g.spectrum_ncard (A.gen j').2.1 (l' (A.s_le_t_pow.1 le_rfl).2.2)), u ▸ ((b n).1.pow e).mul ((A.pull d α k y m _ _).2 g)⟩
theorem product_distribution_via_fin (b) (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.etale_and_subring j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2

variable (t : Stab v C e 𝓗)
include t
theorem scalar_mul_preserves_H (β : 𝓗) (m : γ ∈ D.tag_of 3) : map_int_to_rat γ.1 * β.1 ∈ 𝓗 := let ⟨_, h, _⟩ := existence_of_trivial_psi (v := v) A (t _ β.2).1 m; stab_implies_membership t h
theorem eval_eq_under_gamma_scaling (h : q ∈ symmetric_pair_matrix W v 𝓗) (m : γ ∈ D.tag_of 3) (e : β'.1 = map_int_to_rat γ.1 * β.1) : q β' = q β :=
  let ⟨Ψ, k, i⟩ := existence_of_trivial_psi (v := v) A (t _ β.2).1 m; (h Ψ β β' (e ▸ k)).symm.trans (i _)
variable (W v 𝓗) in
abbrev compatible_subring_structure : Set (symmetric_pair_matrix W v 𝓗 →+* W.F) := Set.range fun β => (Pi.evalRingHom _ β).comp (symmetric_pair_matrix W v 𝓗).subtype
theorem mulSet_finite (diophantine_approximation_property_holds_integral_extension_automorphism : diophantine_approximation_property_integral_extension_automorphism) : (compatible_subring_structure W v 𝓗).Finite := by
  obtain ⟨E, h⟩ := (diophantine_approximation_property_holds_integral_extension_automorphism D).2.2.1 (p ^ e) 3 three_is_positive_and_divisible_by_three
  refine ((E.finite_toSet.preimage (f := fun β : 𝓗 => β.1) Subtype.val_injective.injOn).image fun β =>
    (Pi.evalRingHom _ β).comp (symmetric_pair_matrix W v 𝓗).subtype).subset (Set.range_subset_iff.2 fun β => ?_)
  obtain ⟨α, m, γ, k, u⟩ := h β (t _ β.2).1
  have : map_int_to_rat γ⁻¹.1 * β.1 = α := by rw [u, ← mul_assoc, ← character_mul_homomorphism, inv_mul_cancel, Units.val_one, norm_one_integral_extension_automorphism, one_mul]
  exact ⟨⟨α, this ▸ scalar_mul_preserves_H A t β (inv_mem k)⟩, m, RingHom.ext fun q => (eval_eq_under_gamma_scaling A t q.2 k u).symm⟩
theorem energy_bounded_degree (l) : (fun β => W.ζ β.1 l / W.ζ 1 (W.i j)) ∈ restricted_subring_def W v j 𝓗 := mem_restricted_subring_iff.2 ⟨fun _ β β' ⟨_, _, _, _, _, _, _, m, k, h⟩ =>
  h.hk _ _ _ _ _ _ (t _ β.2).1 (t _ β'.2).1 m k _ _, fun β => integral_closure_monotone_of_subset A.Z_bounded_by_S_join_finite_range_eventually_constant (A.val _ _ (t _ β.2).1 _ _).1⟩
omit t
variable (V : W.valuation_subring_properties N v)
include V
theorem implies_derivation_transfer_character_space (h : direct_sum_decomposition v.V σ) : stabilizer_of_coloring K σ := by
  have := A.fin.1
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 V.pr.1.ne_zero
  have al : ∀ a ∈ K, IsAlgebraic ℚ a := fun a m => (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : K)).algHom K.val
  have k : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m m' => sub_eq_zero.1 (congrArg Subtype.val (krull_intersection_zero (a := ⟨_, sub_mem ((h a (al a m)).2 m') m'⟩)
    V.pr.2.2.1.toIsHausdorff fun k => by
      obtain ⟨z, u⟩ := valuation_divisibility_by_p_power V.pr.1.ne_zero V.pr.2.2.2 m m' k
      exact ⟨⟨_, sub_mem ((h _ (al _ (div_mem (sub_mem m (intCast_mem K z)) (pow_mem (natCast_mem K p) k)))).2 u) u⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (k a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (k _ (inv_mem m) u))
theorem constant_map_in_character_space (m : a ∈ W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F (fixed_subring_complex v)) : (fun _ => a) ∈ restricted_subring_def W v j 𝓗 := mem_restricted_subring_iff.2 ⟨fun Ψ _ _ ⟨σ, _, _, _, _, c, _, _, _, h⟩ =>
  sup_le (c := Ψ.toRingHom.eqLocus (.id _)) (psi_fixes_generator_set A (implies_derivation_transfer_character_space A V c) h) (integral_closure_le_of_mem fun z k => h.cs z z (mem_fixed_subring_iff_derivation_transfer_character_space.1 k σ c).symm) m,
  fun _ => subset_integral_closure (sup_le_sup_left (integral_closure_monotone_integral_extension_automorphism le_top) _ m)⟩
theorem d_operator_preserves_character_space (reg : ring_closure_property) (b) (m : q ∈ restricted_subring_def W v j 𝓗) : (fun β => W.d j b (q β)) ∈ restricted_subring_def W v j 𝓗 := by
  refine mem_restricted_subring_iff.2 ⟨fun Ψ β β' h => ?_, fun β => (reg _ _ _ _ W _ H N A j j).1 b _ ((mem_restricted_subring_iff.1 m).2 β)⟩
  have k : is_derivation_subring_filter_adjoin Ψ.toRingHom fun a => Ψ (W.d j b a) - W.d j b (Ψ a) := ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩
  obtain ⟨σ, _, _, _, _, c, _, _, _, g⟩ := id h
  have f := psi_fixes_generator_set (j := j) A (implies_derivation_transfer_character_space A V c) g
  have l : W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤ ≤ proj_second_component k := sup_le (fun a u => sub_eq_zero.2 (by rw [f a u, f _ (product_distribution_via_fin A b u)])) fun a u => derivation_vanishes_on_algebraic_elements_derivation_transfer_character_space k (integral_element_is_algebraic_derivation_transfer_character_space u)
  exact (sub_eq_zero.1 (k.integrality_transfer_through_injective_map (A := ↥(W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤)) Ψ.injective (fun a => l a.2) (IsIntegral.isAlgebraic ((mem_restricted_subring_iff.1 m).2 β)))).trans
    (congrArg _ (m.1 Ψ β β' h))
theorem hensel_lemma_style (reg : ring_closure_property) (m : a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤)) (h : ∀ σ y y' u Ψ, direct_sum_decomposition v.V σ → C.is_Galois_equivariant_pair σ y y' u → W.group_action_on_matroid σ u Ψ → Ψ a = a) :
    a ∈ W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F (fixed_subring_complex v) := by
  have m_divisible_by_three : a ∈ W.OpSubgroupStructure 3 := invariant_characterization.2 fun γ k => (A.ext fun y z e => (A.relation_equiv_under_gamma_action k e.1).2 (by
    have g := action_element_satisfies_C_relation (C := C) k e.1
    obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
    obtain ⟨M, o, i⟩ := A.compatible_structure_canonical_family a
    exact h _ _ _ _ Ψ (fun _ _ => Iff.rfl) g t ▸ (t.lv M o a).2 i _ _ _ _ g congruent_mod_N_refl e)).symm
  obtain ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j).2.2 1 1 positive_d
  obtain ⟨n, k⟩ := (r' ⊤ r).2.2.2.2 a ⟨m_divisible_by_three, integral_closure_monotone_of_subset (sup_le_sup_right le_sup_left _) m⟩
  refine torus_integral (G := direct_sum_decomposition v.V) (fun _ _ => Iff.rfl) (fun σ τ b c x g => (c _ (g.algHom σ.toRingHom.toRatAlgHom)).trans (b x g))
    (fun _ => mem_fixed_subring_iff_derivation_transfer_character_space.2) (localization_le_of_inverse_in (le_sup_left (a := W.S j) (A.h_in_S_j j)) (A.gen j).2.1 le_rfl (le_sup_left (a := W.S j) (A.s_le_t_pow.1 le_rfl).2.2)
      ⟨_, sup_le le_sup_left ((A.p_adic_norm_formula _).trans A.Z_bounded_by_S_join_finite_range_eventually_constant) k⟩) fun σ c => ?_
  obtain ⟨y, o, -⟩ := A.den ∅
  have f := implies_derivation_transfer_character_space A V c
  obtain ⟨y', u, g, -⟩ := (C.ex 3 σ three_pos dvd_rfl (f _ A.fin.2.1)).1 y o
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ f g
  exact ⟨Ψ.toRingHom, psi_fixes_generator_set A f t, fun z => t.cs z _ rfl, h _ _ _ _ _ c g t⟩
include t
theorem h_function_in_character_space (j') : (fun β => W.h (W.i j) j' β.1) ∈ restricted_subring_def W v j 𝓗 := by
  convert eval₂_mem (f := (Pi.constRingHom 𝓗 W.F).comp W.κ) (p := W.U j') (fun _ _ => constant_map_in_character_space A V (le_sup_left (a := W.S j) (A.kappa_in_S_j _)))
    (energy_bounded_degree A t) using 1
  exact _root_.funext fun β => (eval₂_comp_left (Pi.evalRingHom (fun _ => W.F) β) ((Pi.constRingHom 𝓗 W.F).comp W.κ)
    (fun l β => W.ζ β.1 l / W.ζ 1 (W.i j)) (W.U j')).symm
variable (diophantine_approximation_property_holds_integral_extension_automorphism : diophantine_approximation_property_integral_extension_automorphism) (co_exp_ad_eq_xi : period_axiom) (reg : ring_closure_property) (commute_conjugate_swap : galois_action_on_lattices)
include diophantine_approximation_property_holds_integral_extension_automorphism co_exp_ad_eq_xi reg commute_conjugate_swap
theorem c_and_pi_in_module (j') : (∀ a b, (fun β => W.c j j' β.1 a b) ∈ property_N (h_function_in_character_space (j := j) A t V j') ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈
    property_N (h_function_in_character_space (j := j) A t V j')) ∧ ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ property_N (h_function_in_character_space (j := j) A t V j') := by
  have r := fun β : 𝓗 => let ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j').2.2 _ _ (t _ β.2).1; r' ⊤ r
  have h := mem_restricted_subring_iff.1 (h_function_in_character_space (j := j) A t V j')
  have k : ∀ q ∈ symmetric_pair_matrix W v 𝓗, (∀ β, q β ∈ W.OpSubgroupStructure (3 * (p ^ e) ^ 2) ⊓ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ W.pS β.1 (W.S j') ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤)) →
      q ∈ property_N (h_function_in_character_space (j := j) A t V j') := fun q m i => by
    have := (mulSet_finite A t diophantine_approximation_property_holds_integral_extension_automorphism).to_subtype
    obtain ⟨n, o⟩ := uniform_power_annihilates_finite_family (L := W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤)) (h := fun b : compatible_subring_structure W v 𝓗 => b.1 ⟨_, h.1⟩) (a := fun b => b.1 ⟨q, m⟩)
      (by rintro ⟨_, β, rfl⟩; exact h.2 β) (by
        rintro ⟨_, β, rfl⟩
        obtain ⟨n, o⟩ := (r β).2.2.2.2 _ (i β)
        exact ⟨_, sup_le (le_sup_left.trans subset_integral_closure) (inf_le_right.trans (integral_closure_monotone_of_subset A.Z_bounded_by_S_join_finite_range_eventually_constant)) o⟩)
    exact ⟨n, mem_restricted_subring_iff.2 ⟨mul_mem (pow_mem h.1 n) m, fun β => o ⟨_, β, rfl⟩⟩⟩
  have c : ∀ a b, (fun β => W.c j j' β.1 a b) ∈ symmetric_pair_matrix W v 𝓗 := fun a b Ψ β β' m => psi_equality_under_galois A co_exp_ad_eq_xi (t _ β.2).1 (t _ β'.2).1 m
    fun σ x x' w w' z c n n' g => (commute_conjugate_swap _ _ _ _ W _ H N A j j' σ _ _ _ x x' w w' (implies_derivation_transfer_character_space A V c) (t _ β.2).1 n n' g).2.1 a b z
  refine ⟨fun a b => ⟨k _ (c a b) fun β => ((r β).1 a b).2, k _ (fun Ψ β β' m => ?_) fun β => ((r β).1 a b).1⟩,
    fun a m => k _ (fun Ψ β β' o => psi_equality_under_galois A co_exp_ad_eq_xi (t _ β.2).1 (t _ β'.2).1 o fun σ x x' w w' z c n n' g f => ?_) fun β => (r β).2.2.2.1 ⟨a, m, rfl⟩⟩
  · exact congrFun₂ ((inv_map_ring_hom Ψ.toRingHom (A.hk j j' _ _ (t _ β.2).1).1.lie.1).trans (congrArg _ (Matrix.ext fun a b => c a b Ψ β β' m))) a b
  obtain ⟨Φ, o⟩ := A.act _ _ _ _ (implies_derivation_transfer_character_space A V c) n'
  exact (A.pull _ _ (t _ β'.2).1 _ (C.wf _ _ _ _ n).2.1 _ _).2 (psi_fixes_generator_set A (implies_derivation_transfer_character_space A V c) o a m ▸
    (o.lv 3 three_is_positive_and_divisible_by_three a).2 (A.S_le_of_three_dvd_M dvd_rfl m) _ _ _ _ n' congruent_mod_N_refl ((A.pull _ _ (t _ β.2).1 _ f.1 _ _).1 f))
theorem beta_equality_under (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ restricted_subring_def W v j 𝓗, ∀ z, W.set_indicator_representation y (q β) z → W.set_indicator_representation y (q β') z)
    (e : transpose_2 (D' := D) β.1 y = transpose_2 β'.1 y) : β'.1 = β.1 := by
  have k := (t _ β.2).1
  have k' := (t _ β'.2).1
  obtain ⟨j', l'⟩ := exists_index_below_level A (action_preserves_X_integral_extension_automorphism k m)
  obtain ⟨c, c1, c2⟩ := (A.hk j j' _ _ k).2 y m l l'
  obtain ⟨c', abs_le_one_cases, main_result_step_three⟩ := (A.hk j j' _ _ k').2 y m l (e ▸ l')
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity⟩ := nonzero_witness_exists A k m l l'
  have u := (c_and_pi_in_module (j := j) A t V diophantine_approximation_property_holds_integral_extension_automorphism co_exp_ad_eq_xi reg commute_conjugate_swap j').1
  obtain rfl : c = c' := Matrix.ext fun a b => let ⟨n, o⟩ := (u a b).1; mul_left_cancel₀ (pow_ne_zero n w_is_grade_zero)
    ((h _ o _ ((w_of_EE_identity.pow n).mul (c1 a b))).is_lift_unique (((h _ (h_function_in_character_space A t V j') _ w_of_EE_identity).pow n).mul (abs_le_one_cases a b)))
  have i : ∀ a b, (W.c j j' β.1)⁻¹ a b ∈ W.L y := fun a b => let ⟨n, o⟩ := (u a b).2
    localization_le_of_inverse_in w_of_EE_identity.lift_zero_mem (A.h_alpha_nonzero k (A.zeta_one_nonzero j)) le_rfl (A.action_preserves_membership w_of_EE_identity w_is_grade_zero).lift_zero_mem ⟨n, A.sup_level_bound m l ((mem_restricted_subring_iff.1 o).2 β)⟩
  have i' : (of fun a b => W.ev y ⟨_, i a b⟩) * c = 1 := Matrix.ext fun a b => mul_apply.trans <| set_indicator_representation.is_lift_unique
    (cong_app_finset_sum m Finset.univ fun r _ => (rel_exists_ev m ⟨_, i a r⟩).mul (c1 r b)) (by
    rw [← mul_apply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (A.hk j j' _ _ k).1.lie.1), one_apply, one_apply]
    split_ifs; exacts [cong_app_one m, cong_app_zero m])
  have E : W.E j y * le_pow_base_bound (β.1⁻¹ * β'.1) = W.E j y := by
    rw [← Matrix.one_mul (W.E j y), ← i', Matrix.mul_assoc _ c, Matrix.mul_assoc, ← c2, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, ← mul_assoc, right_inv_2 k,
      one_mul, c2, e, main_result_step_three]
  obtain ⟨⟨g, o⟩, f, -⟩ := A.fr j y _ (exists_shift_adjusting m l)
  have := (diophantine_approximation_property_holds_integral_extension_automorphism D).2.2.2 _ _ (mul_integral_extension_automorphism_3 (inv_integral_extension_automorphism k) k') (fun r x n => derivation_all_vars_under_relation (((f g o).1.2.2.1 _).1 ?_ x n)) fun r n => ?_
  · rw [← one_mul β'.1, ← right_inv_2 k, mul_assoc, this, mul_one]
  · rw [show Rat.cast ∘ (_ *ᵥ r) = _ from evaluation_subspace.P.ring_hom_map_matVec_mul (Rat.castHom ℂ) _ r, mulVec_mulVec, Matrix.map_sub _ (map_sub _), Matrix.mul_assoc, Matrix.mul_sub]
    exact (congrArg (fun x => (g * (x - _)) *ᵥ _) E).trans (by simp)
  have c : ∀ r : ℚ, W.set_indicator_representation y r r := fun r => by simpa using A.equiv_algebraMap m r
  rw [← mulVec_mulVec, show β'.1 *ᵥ r = β.1 *ᵥ r from funext fun i => Rat.cast_injective ((c _).is_lift_unique (h (fun β => ((β.1 *ᵥ r) i : ℚ))
    (mem_restricted_subring_iff.2 ⟨fun Ψ β β' ⟨_, _, _, _, _, _, a, b, c, _⟩ => (map_ratCast Ψ _).trans
      (congrArg (fun x : vec_2 D.n ℚ => (x i : W.F)) (((co_exp_ad_eq_xi D C _ _ _ _ _ _ (t _ β.2).1 a).2.1 _ _ _ _ b c).2.1 r n).symm), fun β => subset_integral_closure (le_sup_right (a := W.S j)
        ⟨_, trivial, map_ratCast _ _⟩)⟩) _ (c _))), mulVec_mulVec, left_inv_2 k, one_mulVec]
theorem inst_mem_setOf (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ restricted_subring_def W v j 𝓗, ∀ z, W.set_indicator_representation y (q β) z → W.set_indicator_representation y (q β') z) :
    ∃ γ ∈ D.tag_of 3, β'.1 = map_int_to_rat γ.1 * β.1 := by
  have n := A.theta_nonzero_divisibility_equivariance m l
  have k := fun (β : 𝓗) l => (A.val _ _ (t _ β.2).1 (W.i j) l).2 y m
  have a := (k β (W.i j)).1
  have b := (k β' (W.i j)).1
  obtain ⟨γ, g, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ (action_preserves_X_integral_extension_automorphism (t _ β.2).1 m) _ (action_preserves_X_integral_extension_automorphism (t _ β'.2).1 m)).1
    ⟨_, div_ne_zero (pow_ne_zero W.k b) (pow_ne_zero W.k a), funext fun i => by
      have := (h _ (energy_bounded_degree A t i) _ ((k β i).2 n).1).is_lift_unique ((k β' i).2 n).1
      rw [Pi.smul_apply, smul_eq_mul]; field_simp at this ⊢; linear_combination -this⟩
  exact ⟨γ, g, beta_equality_under (β := ⟨_, scalar_mul_preserves_H A t β g⟩) A t V diophantine_approximation_property_holds_integral_extension_automorphism co_exp_ad_eq_xi reg commute_conjugate_swap m l (fun q o z => 
    (eval_eq_under_gamma_scaling (β' := ⟨_, scalar_mul_preserves_H A t β g⟩) A t o.1 g rfl).symm ▸ h q o z)
    (by rw [e, ← hom_group_action_equiv, ← hom_composition_action])⟩
omit A t V diophantine_approximation_property_holds_integral_extension_automorphism co_exp_ad_eq_xi reg commute_conjugate_swap in
structure good_subring_structure (Q : Subring (𝓗 → W.F)) (μ : ↥(W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F (fixed_subring_complex v)) →+* Q) (G : Fin (C.r 3) → Q) : Prop where
  mu : ∀ a β, (μ a).1 β = a
  etale_and_subring : μ.Etale ∧ μ.Finite
  g : ∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)
  sp : Ideal.span (Set.range G) = ⊤
  d : ∀ b, ∀ q ∈ Q, (fun β => W.d j b (q β)) ∈ Q
  h : ∀ j', ∃ m : (fun β => W.h (W.i j) j' β.1) ∈ Q, (∀ a b, (fun β => W.c j j' β.1 a b) ∈ property_N m ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈ property_N m) ∧
    ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ property_N m
  pr : ∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I
  pt : ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧ ∀ z : Q →+* ℂ, W.triplet_structure y (z.comp μ) →
    ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.set_indicator_representation y (q.1 β') (z q)) ↔ ∃ γ ∈ D.tag_of 3, β'.1 = map_int_to_rat γ.1 * β
theorem diagonal_torus_element_root_group_frobenius (pushout_derivation_lifting : pushout_and_derivation_lifting) (tale_finite_criterion_placeholder : tale_finite_criterion) (pt : embedding_existence_property) : ∃ Q μ G, good_subring_structure (W := W) (v := v) (j := j) (𝓗 := 𝓗) Q μ G := by
  have := (mulSet_finite A t diophantine_approximation_property_holds_integral_extension_automorphism).fintype
  let μ : ↥(W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F (fixed_subring_complex v)) →+* restricted_subring_def W v j 𝓗 := ((Pi.constRingHom 𝓗 W.F).comp (Subring.subtype _)).codRestrict _ fun a => constant_map_in_character_space A V a.2
  let pr : compatible_subring_structure W v 𝓗 → restricted_subring_def W v j 𝓗 →+* W.F := fun b => b.1.comp (inclusion inf_le_left)
  have e : ∀ b, (pr b).comp μ = Subring.subtype _ := by rintro ⟨_, β, rfl⟩; rfl
  have i : ∀ q, (∀ b, pr b q = 0) → q = 0 := fun q h => Subtype.ext (_root_.funext fun β => h ⟨_, β, rfl⟩)
  have bounded_integrality_implies_subring : ∀ b q, pr b q ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤) := by rintro ⟨_, β, rfl⟩ q; exact (mem_restricted_subring_iff.1 q.2).2 β
  have c : ∀ q n, (prod_X_sub_C (pr · q)).coeff n ∈ W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F (fixed_subring_complex v) := fun q n => hensel_lemma_style A V reg (embed_maps_to_span (bounded_integrality_implies_subring · q) n) fun σ y y' u Ψ a b g => by
    suffices h : ∀ b : compatible_subring_structure W v 𝓗, Ψ.toRingHom.comp b.1 ∈ compatible_subring_structure W v 𝓗 from coeff_prod_X_sub_C_fixed (f := Ψ.toRingHom) (φ := fun b => ⟨_, h b⟩)
      (fun _ _ e => Subtype.ext (RingHom.ext fun q => Ψ.injective (RingHom.congr_fun (congrArg Subtype.val e) q))) (fun _ => by rfl) n
    rintro ⟨_, β, rfl⟩
    obtain ⟨x, w, m, -⟩ := C_relation_eval_divisibility b three_pos dvd_rfl (action_preserves_X_integral_extension_automorphism (t _ β.2).1 (C.wf _ _ _ _ b).1)
    obtain ⟨β', -, k, rfl⟩ := (co_exp_ad_eq_xi D C _ _ _ _ _ _ (t _ β.2).1 b).1 _ _ m
    have o : projector_pair_structure W v Ψ β β' := ⟨_, _, _, _, _, a, b, m, k, g⟩
    exact ⟨⟨β', stab_implies_membership t o⟩, RingHom.ext fun q => (q.2 Ψ β ⟨β', _⟩ o).symm⟩
  have dt : ∀ a b, W.d j a ((W.P j).t b) = if a = b then 1 else 0 := fun a b => by
    rw [← (A.etale_and_subring j).2.2.2.1, ((A.etale_and_subring j).2.1.dt a b).1]; split_ifs <;> rfl
  have seminorm_vanishes_on_j : ∀ b, ∀ a ∈ fixed_subfield_def W v, W.d j b a = 0 := fun b a m => derivation_vanishes_on_algebraic_elements_derivation_transfer_character_space (standard_derivation_is_derivation_like _) (integral_element_is_algebraic_derivation_transfer_character_space m)
  have e0 := eval_hom_is_etale pushout_derivation_lifting (fixed_subfield_def W v) (A.etale_and_subring j).1 dt seminorm_vanishes_on_j
  have etale_and_subring := tale_finite_criterion_placeholder _ _ _ _ μ pr _ _ _ _ (fixed_subfield_def W v) _ e0 dt seminorm_vanishes_on_j e i (fun b q => ⟨⟨_, d_operator_preserves_character_space A V reg b q.2⟩, by rintro ⟨_, β, rfl⟩; rfl⟩)
    fun q => (poly_eval_comp e i c q).imp fun _ h => h.1
  have scaling_factor_existence : ∀ y (z : restricted_subring_def W v j 𝓗 →+* ℂ), W.triplet_structure y (z.comp μ) → ∃ β, ∀ q, W.set_indicator_representation y (q.1 β) (z q) := fun y z h => by
    obtain ⟨⟨_, β, rfl⟩, k⟩ := factorization_exponent_stability_result e i c h.le (fun b q => A.sup_level_bound h.lift_zero_mem (le_sup_left.trans h.le) (bounded_integrality_implies_subring b q)) (W.ev y) z (h.is_lift_unique (exists_shift_adjusting h.lift_zero_mem _))
    exact ⟨β, fun q => ⟨h.lift_zero_mem, _, (k q).symm⟩⟩
  refine ⟨_, μ, fun l => ⟨_, energy_bounded_degree A t l⟩, fun _ _ => rfl, etale_and_subring, fun _ _ => rfl, by_contra fun n => ?_, fun b _ => d_operator_preserves_character_space A V reg b,
    fun j' => ⟨_, c_and_pi_in_module A t V diophantine_approximation_property_holds_integral_extension_automorphism co_exp_ad_eq_xi reg commute_conjugate_swap j'⟩, fun I h => let ⟨⟨_, β, rfl⟩, k⟩ := algebraic_fixed_point i I h; ⟨β, k⟩,
    fun y m l => ⟨fun q β => A.sup_level_bound m l ((mem_restricted_subring_iff.1 q.2).2 β), fun z h => let ⟨β, k⟩ := scaling_factor_existence y z h; ⟨β, fun β' => ⟨fun k' =>
      inst_mem_setOf A t V diophantine_approximation_property_holds_integral_extension_automorphism co_exp_ad_eq_xi reg commute_conjugate_swap m l fun q o w f => (k ⟨q, o⟩).is_lift_unique f ▸ k' ⟨q, o⟩, fun ⟨γ, g, f⟩ q => (eval_eq_under_gamma_scaling A t q.2.1 g f).symm ▸ k q⟩⟩⟩⟩
  have lqlam_eq_j : ∀ y ∈ D.X, ring_hom_agreement_on_vanishing_elements W.F (fixed_subring_complex v) ≤ W.L y := fun y m => integral_closure_le_of_mem fun c _ => (A.equiv_algebraMap m c).lift_zero_mem
  obtain ⟨x, m, -⟩ := A.den ∅
  obtain ⟨z, a, b⟩ := null (k := fixed_subfield_def W v) (f := μ.comp (inclusion le_sup_right)) (etale_and_subring.2.finiteType.comp (by
    have := (etale_implies_finite_type_derivation_transfer_character_space e0).comp (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType (fixed_subfield_def W v).toSubring _))
    rwa [algebraMap_eq, eval₂Hom_comp_C] at this)) ((W.ev x).comp (inclusion (lqlam_eq_j x m))) n
  have a' : ∀ y ∈ D.X, W.triplet_structure y ((z.comp μ).comp (inclusion le_sup_right)) := by
    rintro y o ⟨_, c, r, rfl⟩
    exact ((A.equiv_algebraMap m c).2.2.symm.trans (RingHom.congr_fun a ⟨_, c, r, rfl⟩).symm) ▸ A.equiv_algebraMap o c
  obtain ⟨y, o⟩ := ((pt _ _ _ _ W _ H N A j).2.1 ((z.comp μ).comp (inclusion le_sup_left))).1.2 fun ⟨_, _⟩ r f => by
    obtain ⟨c, g, -, g'⟩ := A.entropy_bound_function r
    subst f
    exact (a' x m ⟨_, c, mem_fixed_subring_iff_derivation_transfer_character_space.2 fun σ h => implies_derivation_transfer_character_space A V h c.1 (g ▸ (r : K).2), g'.symm⟩).is_lift_unique (A.relation_kappa_a m r)
  obtain ⟨β, k⟩ := scaling_factor_existence y z (o.height_sup_le_bounded_arithmetic_instances_3 (a' y o.lift_zero_mem))
  refine (C.base 3 three_pos dvd_rfl).1.model.ne _ (action_preserves_X_integral_extension_automorphism (t _ β.2).1 o.lift_zero_mem) (_root_.funext fun l => ?_)
  obtain ⟨f, g⟩ := (A.val _ _ (t _ β.2).1 (W.i j) l).2 y o.lift_zero_mem
  have n := A.theta_nonzero_divisibility_equivariance o.lift_zero_mem o.le
  exact (div_eq_zero_iff.1 (((g n).1.is_lift_unique (k ⟨_, energy_bounded_degree A t l⟩)).trans (b _ (Ideal.subset_span ⟨l, rfl⟩)))).resolve_right
    (mul_ne_zero (pow_ne_zero _ f) n)
omit A t V
theorem poly_size_bound (pushout_derivation_lifting : pushout_and_derivation_lifting) (tale_finite_criterion_placeholder : tale_finite_criterion) (pt : embedding_existence_property) : fixed_torus_set := fun _ _ _ _ W _ _ _ A _ _ _ V j _ 𝓗 t => by
  obtain ⟨Q, μ, G, h⟩ := diagonal_torus_element_root_group_frobenius (j := j) A t V diophantine_approximation_property_holds_integral_extension_automorphism co_exp_ad_eq_xi reg commute_conjugate_swap pushout_derivation_lifting tale_finite_criterion_placeholder pt
  refine ⟨Q, μ, G, h.mu, h.etale_and_subring.1, h.etale_and_subring.2, h.g, h.sp, fun j' => ?_, h.pr, h.pt⟩
  obtain ⟨m, k, -⟩ := h.h j'
  obtain ⟨n, o⟩ := uniform_power_annihilates_finite_family (a := fun x : Bool × _ × _ => fun β : 𝓗 => (bif x.1 then W.c j j' β else (W.c j j' β)⁻¹) x.2.1 x.2.2) (fun _ => m)
    fun | (true, a, b) => (k a b).1 | (false, a, b) => (k a b).2
  exact ⟨n, of fun a b => ⟨_, o (true, a, b)⟩, of fun a b => ⟨_, o (false, a, b)⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_transfer_character_space
