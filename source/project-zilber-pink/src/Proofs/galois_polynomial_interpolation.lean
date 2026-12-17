import Proofs.p_adic_matrix_truncation
import Proofs.algebraic_closure_nullstellensatz
import Proofs.zariski_closure_analytic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.M
open Matrix almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.Z.OpSubgroupStructure Filter Topology
open MvPolynomial (eval X zeroLocus vanishingIdeal eval_X eval_C aeval)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (proportional_entries_from algebraic_closure_Q_in_C filtered_module_data)

section
variable {ι A : Type} [Fintype ι]
lemma eval_nonvanishing_implies_closure {E : Set (ι → ℂ)} (h : ∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z, polynomial_closure E z → eval z h ≠ 0 → z ∈ E) {z : ι → ℂ} (hz : polynomial_closure E z) :
    z ∈ closure E := by
  have pr : ∀ y : ι → ℂ, (RingHom.ker (eval y)).IsPrime := fun y => RingHom.ker_isPrime _
  obtain ⟨P, p1, p2⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ E) (J := RingHom.ker (eval z)) fun p u => hz p u
  obtain ⟨g, g1, g2⟩ := Z.A.minimal_prime_avoidance_element p1
  obtain ⟨e, e1, e2⟩ : ∃ e ∈ E, eval e g ≠ 0 := by
    by_contra! w
    exact g1 (p1.1.2 w)
  obtain ⟨f, f1, f2⟩ := h e e1
  exact closure_mono (fun y u => f2 y (fun Q q => u.1 Q (p1.1.2 q)) u.2)
    (Z.A.rat_matrix_integer_lift p1.1.1 (fun w => f1 (g2 _ (pr e) (fun _ u => u e e1) e2 w)) fun _ u => p2 u)
omit [Fintype ι] in
lemma eventual_property_implies_finite_dim_extension {K : Type} [Field K] (ν : AbsoluteValue K ℝ) {l : Filter A} {e : A → ι → K} {z : ι → K}
    (h : ∀ i, Tendsto (fun a => ν (e a i - z i)) l (𝓝 0)) (P : MvPolynomial ι K) :
    Tendsto (fun a => ν (eval (e a) P - eval z P)) l (𝓝 0) := by
  letI := ν.toNormedField
  exact tendsto_iff_norm_sub_tendsto_zero.1 ((P.continuous_eval.tendsto z).comp
    (tendsto_pi_nhds.2 fun i => tendsto_iff_norm_sub_tendsto_zero.2 (h i)))
lemma ultralimit (ν : AbsoluteValue ℂ ℝ) (𝒰 : Ultrafilter A) {e : A → ι → ℂ} (b : ∀ i, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (e a i) ≤ B)
    {F : Set (ι → ℂ)} (f : F.Finite) (h : ∀ z, (∀ P, Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) → eval z P = 0) → z ∈ F) :
    ∃ z ∈ F, ∀ i, Tendsto (fun a => ν (e a i - z i)) 𝒰 (𝓝 0) := by
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ P, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨ν c, .of_forall fun a => by rw [eval_C]⟩
    | add P Q p q =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, q
      exact ⟨B + B', (p.and q).mono fun a k => by rw [map_add]; exact (ν.add_le _ _).trans (add_le_add k.1 k.2)⟩
    | mul_X P i p =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, b i
      exact ⟨B * B', (p.and q).mono fun a k => by
        rw [map_mul (eval _), eval_X, map_mul]; exact mul_le_mul k.1 k.2 (ν.nonneg _) ((ν.nonneg _).trans k.1)⟩
  have sq : ∀ P Q (B : ℝ), (∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B * ν (eval (e a) Q)) →
      Tendsto (fun a => ν (eval (e a) Q)) 𝒰 (𝓝 0) → Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) := fun P Q B k t =>
    squeeze_zero' (.of_forall fun _ => ν.nonneg _) k (mul_zero B ▸ t.const_mul B)
  let J : Ideal (MvPolynomial ι ℂ) := ⟨⟨⟨{P | Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0)}, fun p q => squeeze_zero
    (fun _ => ν.nonneg _) (fun _ => by rw [map_add]; exact ν.add_le _ _) (add_zero (0 : ℝ) ▸ Tendsto.add p q)⟩, by simp⟩,
    fun P Q => (extract_witness_from_existential_bounded_field_degree_framework P).elim fun B k => sq _ Q B (k.mono fun a k => by
      rw [smul_eq_mul, map_mul (eval _), map_mul]; exact mul_le_mul_of_nonneg_right k (ν.nonneg _))⟩
  have o : 1 ∉ J := fun k : Tendsto _ _ _ => by simp at k
  have pr : J.IsPrime := ⟨(Ideal.ne_top_iff_one J).2 o, fun {P Q} k => or_iff_not_imp_left.2 fun n => by
    obtain ⟨δ, d, n⟩ : ∃ δ > 0, ¬ ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) < δ := by
      by_contra! w
      exact n (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (ν.nonneg _), w⟩)
    exact sq Q _ δ⁻¹ ((Ultrafilter.eventually_not.2 n).mono fun a c => by
      rw [map_mul (eval _), map_mul, le_inv_mul_iff₀ d]; exact mul_le_mul_of_nonneg_right (not_lt.1 c) (ν.nonneg _)) k⟩
  obtain ⟨z, m, le⟩ := (pr.inf_le' (s := f.toFinset) (f := fun z => RingHom.ker (eval z))).1 fun P k => Z.A.integral_dependence_via_adjoin pr o fun y hy _ =>
    Finset.inf_le (f := fun z => RingHom.ker (eval z)) (f.mem_toFinset.2 (h y hy)) k
  refine ⟨z, f.mem_toFinset.1 m, fun i => ?_⟩
  have : Tendsto _ _ _ := le (show X i - MvPolynomial.C (z i) ∈ RingHom.ker (eval z) by simp)
  simpa only [map_sub, eval_X, eval_C] using this
lemma ring_hom_agreement_on_vanishing_elements {B : Type} (𝒰 : Ultrafilter A) {f : A → B} {S : Set B} (h : S.Finite) (m : ∀ a, f a ∈ S) :
    ∃ a₀, ∀ᶠ a in (𝒰 : Filter A), f a = f a₀ := by
  obtain ⟨b, -, k⟩ := (𝒰.eventually_exists_mem_iff (P := fun b a => f a = b) h).1 (.of_forall fun a => ⟨_, m a, rfl⟩)
  obtain ⟨a, rfl⟩ := k.exists
  exact ⟨a, k⟩
lemma algebraic_element_in_valuation_subring_p_adic_approximation_lemmas {V : ValuationSubring ℂ} (h : ∀ q : ℚ, (q : ℂ) ∈ V) {a : ℂ} (m : IsAlgebraic ℚ a) : a ∈ V :=
  (IsIntegrallyClosed.isIntegral_iff.1 (m.isIntegral.map_of_comp_eq (T := V) ((algebraMap ℚ ℂ).codRestrict V h) (RingHom.id ℂ)
    rfl)).elim fun b e => (show b.1 = a from e) ▸ b.2
lemma ring_hom_common_zero {V : ValuationSubring ℂ} {s : V.toSubring →+* ℂ} (f : fixes_algebraic_elements s) (h : ∀ q : ℚ, (q : ℂ) ∈ V) (ξ : ι → V.toSubring) {P}
    (k : ∀ τ : fixed_weight_structure, (∀ a ∈ algebraic_closure_Q_in_C, τ a = a) → eval (fun j => τ (ξ j)) P = 0) : eval (fun j => s (ξ j)) P = 0 := by
  refine Z.zariski_closure_membership_iff.2 (fun Q q => ?_) P (Z.A.galois_invariant_ideal_membership_valuation_integrality_and_nullstellensatz ι _ P k)
  let φ : algebraic_closure_Q_in_C →+* V.toSubring := (algebraMap algebraic_closure_Q_in_C ℂ).codRestrict _ fun a => algebraic_element_in_valuation_subring_p_adic_approximation_lemmas h (Z.A.element_is_algebraic_over_integers a)
  have e := MvPolynomial.eval₂_comp_left s φ ξ Q
  rw [show MvPolynomial.eval₂ φ ξ Q = 0 from Subtype.ext ((MvPolynomial.eval₂_comp_left V.toSubring.subtype φ ξ Q).trans q), map_zero,
    show s.comp φ = algebraMap algebraic_closure_Q_in_C ℂ from RingHom.ext fun a => f _ (Z.A.element_is_algebraic_over_integers a)] at e
  exact e.symm
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {σ τ : fixed_weight_structure} {x x' y y' : vec_2 D.n ℝ} {u w : ℕ → sq_matrix D.n ℤ} {M : ℕ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)}
variable (c₀ c₁) in
def A_succ2_E1 : Set (Fin (C.r M) ⊕ Fin (C.r 3) → ℂ) :=
  {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧ e = Sum.elim (proportional_entries_from (C.θ M) c₀ x) (proportional_entries_from (C.θ 3) c₁ x)}
section
variable (M0 : 0 < M) (block_matrix_type : 3 ∣ M)
include M0 block_matrix_type
lemma joint_condition_transfer (m : C.is_Galois_equivariant_pair σ y y' u) (c₀ : Fin (C.r M)) : ∃ P : Fin (C.r M) → MvPolynomial (Fin (C.r M) ⊕ Fin (C.r M)) ℂ,
    ∀ τ : fixed_weight_structure, τ (C.ζ M) = σ (C.ζ M) → ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ((∀ k, eval (Sum.elim (fun i => τ (proportional_entries_from (C.θ M) c₀ x i))
      (proportional_entries_from (C.θ M) c₀ x)) (P k) = 0) ↔ (transfer_from_class C).transfer_relation_at_N τ u M x x) := by
  obtain ⟨A, a, h⟩ := C.lin M σ y y' u M0 block_matrix_type m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  refine ⟨fun k => ∑ l, MvPolynomial.C (A k l) * X (.inr l) - (∑ l, MvPolynomial.C (A c₀ l) * X (.inr l)) * X (.inl k),
    fun τ z x hx n => ?_⟩
  have ex := C.ex M (τ.trans σ.symm) M0 block_matrix_type (σ.symm_apply_eq.2 z)
  obtain ⟨x₂, t, m₁, t1⟩ := ex.1 x hx
  obtain ⟨-, h₂, s, s0, e₂⟩ := ex.2 _ _ _ m₁ t1
  obtain ⟨x₃, v, m₂, v1⟩ := (h x₂ h₂).1
  obtain ⟨s', s1, e₃⟩ := (h x₂ h₂).2 _ _ m₂ v1
  have m₃ := C.mul _ _ _ _ _ _ _ m₁ m₂
  rw [show (τ.trans σ.symm).trans σ = τ from RingEquiv.ext fun _ => σ.apply_symm_apply _] at m₃
  have c₃ : congruent_mod_n M (v M * t M) (u M) := mul_one (u M) ▸ approx_cong_mul v1 t1
  have h₃ := (C.wf _ _ _ _ m₃).2.1
  have n' := (map_ne_zero τ).2 n
  obtain ⟨r, height_zero_real, e⟩ : ∃ r : ℂ, r ≠ 0 ∧ A *ᵥ C.θ M x₃ = r • fun i => τ (proportional_entries_from (C.θ M) c₀ x i) :=
    ⟨s' * σ s * τ (C.θ M x c₀), mul_ne_zero (mul_ne_zero s1 ((map_ne_zero σ).2 s0)) n', e₃.trans (funext fun i => by
      simp only [e₂, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, proportional_entries_from, map_div₀]
      field_simp)⟩
  simp only [map_sub, map_sum, map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  refine Iff.trans (b := valid_params_probabilistic_independence_bounds (C.θ M x₃) (C.θ M x)) ⟨fun k => ?_, fun ⟨q, _, k⟩ => ?_⟩ (((C.base M M0 block_matrix_type).1.sep _ h₃ _ hx).trans
    ⟨fun ⟨β, g, k⟩ => ⟨_, by simpa only [← k] using ((zero_ring_subsingleton D (transfer_from_class C) _ _ _ _ m₃).2.2.1 β (set_antitone_in_M block_matrix_type g)).1,
      one_mul (u M) ▸ approx_cong_mul (unit_in_set_implies_coprime g) c₃⟩, fun k => ?_⟩)
  · have q : proportional_entries_from (C.θ M) c₀ x = ((A *ᵥ proportional_entries_from (C.θ M) c₀ x) c₀ / r) • C.θ M x₃ :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 a.isUnit) (by
        rw [mulVec_smul, e, smul_smul, div_mul_cancel₀ _ height_zero_real]; exact funext k)
    generalize (A *ᵥ proportional_entries_from (C.θ M) c₀ x) c₀ / r = b at q
    rw [inverse_smul, inv_smul_eq_iff₀ n, smul_smul] at q
    exact ⟨_, left_ne_zero_of_mul ((congrFun q c₀).symm.trans_ne n), q⟩
  · have q : A *ᵥ proportional_entries_from (C.θ M) c₀ x = ((C.θ M x c₀)⁻¹ * q * r) • fun i => τ (proportional_entries_from (C.θ M) c₀ x i) := by
      rw [mul_smul, mul_smul, ← e, ← mulVec_smul, ← k, ← mulVec_smul, inverse_smul]
    exact fun l => (congrFun q l).trans (congrArg (· * _) ((congrFun q c₀).trans (by
      rw [Pi.smul_apply, proportional_entries_from, div_self n, map_one, smul_eq_mul, mul_one])).symm)
  obtain ⟨β, g, _, rfl, k⟩ := (transfer_from_class C).orbit_preservation_under_relation M0 block_matrix_type (commutativity_of_invertible_product (i M M0)) ⟨_, m₃, c₃⟩ k ⟨1, one_mem _, x, rfl, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one x).symm⟩
  exact ⟨β, g, k⟩
lemma matrix_conjugate (h : ∀ a ∈ algebraic_closure_Q_in_C, τ a = a) (m : x ∈ D.X) :
    ∃ x' t, C.is_Galois_equivariant_pair τ x x' t ∧ congruent_mod_n M (t M) 1 ∧ filtered_module_data D.X (C.θ M) τ x x' ∧ filtered_module_data D.X (C.θ 3) τ x x' := by
  have ex := C.ex M τ M0 block_matrix_type (h _ (zeta_M_in_set_for_divisible_M C M0 block_matrix_type))
  obtain ⟨x', t, matrix_right_inverse, matrix_left_inverse⟩ := ex.1 x m
  exact ⟨x', t, matrix_right_inverse, matrix_left_inverse, ex.2 _ _ _ matrix_right_inverse matrix_left_inverse,
    (C.ex 3 τ three_pos dvd_rfl (h _ (zeta_M_in_set_for_divisible_M C three_pos dvd_rfl))).2 _ _ _ matrix_right_inverse (C.wf _ _ _ _ matrix_right_inverse).2.2.1⟩
lemma box_sum_over_finite_set (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) {z} (h : polynomial_closure (A_succ2_E1 c₀ c₁) z) (m : y ∈ D.X) (n : C.θ 3 y c₁ ≠ 0) (e : z ∘ .inr = proportional_entries_from (C.θ 3) c₁ y) :
    ∃ γ ∈ D.tag_of 3, C.θ M (multiplicative_action_instance γ y) c₀ ≠ 0 ∧ proportional_entries_from (C.θ M) c₀ (multiplicative_action_instance γ y) = z ∘ .inl := by
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have B := (C.base M M0 block_matrix_type).1
  obtain ⟨𝒰, hE, le⟩ := mem_closure_iff_ultrafilter.1 (eval_nonvanishing_implies_closure (by
    rintro _ ⟨x, m, n, n', rfl⟩
    obtain ⟨S, s1, s2⟩ := B.model.Z_F_family x m
    refine ⟨(∏ i ∈ S, X (.inl i)) * X (.inr c₁), ?_, fun z hz h => ?_⟩
    · simp only [map_mul, map_prod, eval_X]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 s2 i w) n) (div_ne_zero n' n')
    simp only [map_mul, map_prod, eval_X] at h
    obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := matrix_condition_approximation B (hz.map .inl (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl⟩)) ⟨_, s1, left_ne_zero_of_mul h⟩
    have def_delta_weighted_term := (vanishing_injection_component_determination cn c identity_satisfies_predicate (fun γ g => ⟨γ, set_antitone_in_M block_matrix_type g, (one_mul _).trans (mul_one _).symm⟩) C M0 block_matrix_type (a := c₁)
      (hz.map id (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl, congrArg (proportional_entries_from (C.θ 3) c₁) (one_one_id x).symm⟩)) one_le_y_x y2 h_zero_set_cover).trans
      (congrArg _ (one_one_id y))
    exact ⟨y, one_le_y_x, y2, (div_ne_zero_iff.1 ((congrFun def_delta_weighted_term c₁).symm.trans_ne (right_ne_zero_of_mul h))).1, by
      rw [← h_zero_set_cover, ← def_delta_weighted_term]; exact (Sum.elim_comp_inl_inr z).symm⟩) h)
  obtain ⟨q, hq⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun e x => x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧
    e = Sum.elim (proportional_entries_from (C.θ M) c₀ x) (proportional_entries_from (C.θ 3) c₁ x)) hE
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  obtain ⟨T, t1, t2⟩ := (card_le_two_pow_T C).model.Z_F_family y m
  obtain ⟨g, x, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := ultrafilter_limit_point_existence c (card_le_two_pow_T C) three_pos 𝒰 (z := q) (u := z ∘ .inr) (hq.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inr) a.2.2.2)) t1
    (e ▸ Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i w) n)
  obtain ⟨δ, d, rfl⟩ := ((card_le_two_pow_T C).sep _ m _ one_le_y_x).1 (rel_from_commuting_products n def_delta_weighted_term (congrFun (h_self_of_nhds_2.trans e)))
  obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := zmod_char_group_homomorphism M0 𝒰 (g := fun e => (g e)⁻¹) (y2.mono fun _ => inv_mem)
  refine ⟨β * δ, mul_mem bound_iterated d, ?_⟩
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2]
  refine coefficient_ratio_limit c B (scaled_sum_in_lattice bound_iterated one_le_y_x) (tendsto_composition_gamma bound_iterated h_zero_set_cover) (x := q) ((hq.and k_leq_R_bound).mono fun e a => ⟨a.1.2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inl) a.2.2.2))
  have := theta_proportional_under_action B a.2 a.1.1
  rwa [inv_inv, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2] at this
lemma field_element_property (m : y ∈ D.X) : ((fun γ => proportional_entries_from (C.θ M) c₀ (multiplicative_action_instance γ y)) '' D.tag_of 3).Finite := by
  have := NeZero.mk M0.ne'
  refine (Set.finite_range fun B => proportional_entries_from (C.θ M) c₀ (multiplicative_action_instance (Classical.epsilon fun γ => γ ∈ D.tag_of 3 ∧ matrix_int_to_zmod M γ.1 = B) y)).subset ?_
  rintro _ ⟨γ, g, rfl⟩
  obtain ⟨b, e⟩ := Classical.epsilon_spec (p := fun β => β ∈ D.tag_of 3 ∧ matrix_int_to_zmod M β.1 = matrix_int_to_zmod M γ.1) ⟨γ, g, rfl⟩
  have := theta_ratio_equality (c₀ := c₀) (theta_proportional_under_action (C.base M M0 block_matrix_type).1 ((mem_set_iff_norm_and_coprime b g).2 (congruent_mod_N_iff_map_zmod.2 e)) (scaled_sum_in_lattice g m))
  rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel_right] at this
  exact ⟨_, this⟩
end

lemma exists_convergent_subsequence_p_adic {p n : ℕ} [Fact p.Prime] (g : ℕ → Fin n → Fin n → ℤ_[p]) : ∃ G : sq_matrix n ℤ_[p], ∀ j, ∃ i ≥ j, gamma_existence_2 j (of (g i)) = gamma_existence_2 j G := by
  obtain ⟨G, -, φ, m, t⟩ := isCompact_univ.tendsto_subseq fun i => Set.mem_univ (g i)
  refine ⟨G, fun j => ?_⟩
  obtain ⟨i, a, b⟩ := ((eventually_ge_atTop j).and ((tendsto_iff_norm_sub_tendsto_zero.1 t).eventually_le_const
    (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-j : ℤ)))).exists
  exact ⟨φ i, a.trans (m.id_le i), truncation_iff_norm_bound.2 fun k k' => ((norm_le_pi_norm _ k').trans (norm_le_pi_norm (g (φ i) - G) k)).trans b⟩

theorem symplectic_adjoint_linear_map (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : commutation_axiom := fun D C p _ V s y y' i r f q m m' h => by
  suffices H : ∀ j, ∃ γ ∈ D.tag_of 3, ∀ (σ σ' : fixed_weight_structure) (a a' : sq_matrix D.n ℤ_[p]), (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → structure_special_element_closure_congruence C σ y y a → structure_special_element_closure_congruence C σ' y' y' a' → gamma_existence_2 j (a' * over_implies γ.1) = gamma_existence_2 j (over_implies γ.1 * a) by
    choose γ g H using H
    obtain ⟨G, k⟩ := exists_convergent_subsequence_p_adic fun j => over_implies (p := p) (γ j).1
    refine ⟨G, fun j => (k j).elim fun i e => ⟨γ i, g i, truncation_iff_entrywise_divisibility.2 e.2.symm⟩, fun σ σ' a a' a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => truncation_injective fun j => ?_⟩
    obtain ⟨i, l, e⟩ := k j
    rw [map_mul, map_mul, ← e, ← map_mul, ← map_mul]
    exact truncation_monotone_p_adic_approximation_lemmas l (H i σ σ' a a' a1 a2 a3 a_le_t_minus_invR_times_J_with_Q)
  intro j
  have M0 := three_p_pow_j_pos (p := p) (j := j)
  have block_matrix_type := dvd_mul_right 3 (p ^ j)
  have n : C.θ 3 y i ≠ 0 := fun z => (card_le_two_pow_T C).model.ne y m (funext fun k => by rw [(h k).1, z, mul_zero]; rfl)
  have n' : C.θ 3 y' i ≠ 0 := fun z => (card_le_two_pow_T C).model.ne y' m' (funext fun k => by rw [(h k).2, z, mul_zero]; rfl)
  obtain ⟨c₀, n0, b⟩ := finite_family_valuation_bounded V ((C.base _ M0 block_matrix_type).1.model.ne y m)
  obtain ⟨γ, g, n1, e⟩ := box_sum_over_finite_set (c₀ := c₀) M0 block_matrix_type cn matrix_entry_bound_conjTranspose (z := fun l => s (Sum.elim (fun k => ⟨_, b k⟩) r l)) (fun P k => ring_hom_common_zero f q _ fun τ t => by
    obtain ⟨x, _, -, -, delta_x_expansion_sum, delta_eq_difference⟩ := matrix_conjugate (C := C) M0 block_matrix_type t m
    exact k _ ⟨x, delta_x_expansion_sum.2.1, (theta_nonzero_equiv_under_relation delta_x_expansion_sum _).2 n0, (theta_nonzero_equiv_under_relation delta_eq_difference _).2 n, funext (Sum.rec (sigma_preserves delta_x_expansion_sum c₀) fun l =>
      (congrArg τ (eq_div_of_mul_eq n (h l).1.symm)).trans (sigma_preserves delta_eq_difference i l))⟩) m' n' (funext fun l => eq_div_of_mul_eq n' (h l).2.symm)
  refine ⟨γ⁻¹, inv_mem g, fun σ σ' a a' a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => ?_⟩
  obtain ⟨u, k, -⟩ := id a3
  obtain ⟨P, hP⟩ := joint_condition_transfer M0 block_matrix_type k c₀
  have z0 := (C.base _ M0 block_matrix_type).2
  have integer_matrix_one : IsAlgebraic ℚ (σ (C.ζ (3 * p ^ j))) := z0.algHom σ.toRingHom.toRatAlgHom
  obtain ⟨v, v1, v2⟩ := (hP σ' ((congrArg σ' (f ⟨_, algebraic_element_in_valuation_subring_p_adic_approximation_lemmas q z0⟩ z0).symm).trans ((a2 _ ⟨_, algebraic_element_in_valuation_subring_p_adic_approximation_lemmas q integer_matrix_one⟩ rfl).trans (f _ integer_matrix_one))) _
    (scaled_sum_in_lattice g m') n1).1 fun l => by
      refine Eq.trans (congrArg (eval · _) (funext ?_)) (ring_hom_common_zero f q (Sum.elim (fun k => ⟨_, (a1 _).2 (b k)⟩) fun k => ⟨_, b k⟩) fun τ t => ?_)
      · exact Sum.rec (fun k => (congrArg σ' (congrFun e k)).trans (a2 _ _ rfl)) (congrFun e)
      obtain ⟨x, w, w_of_EE_identity, w_of_WEx_identity, delta_x_expansion_sum, -⟩ := matrix_conjugate (C := C) M0 block_matrix_type t m
      obtain ⟨w', W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := C.inv _ _ _ _ w_of_EE_identity
      refine Eq.trans (congrArg (eval · _) (funext ?_)) ((hP ((τ.symm.trans σ).trans τ) ((congrArg (fun z => τ (σ z))
        (τ.symm_apply_eq.2 (t _ (zeta_M_in_set_for_divisible_M C M0 block_matrix_type)).symm)).trans (t _ (mem_algebraicClosure_iff.2 integer_matrix_one))) x delta_x_expansion_sum.2.1 ((theta_nonzero_equiv_under_relation delta_x_expansion_sum _).2 n0)).2
        ⟨_, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ W_cubed_zero k) w_of_EE_identity, ?_⟩ l)
      · exact Sum.rec (fun k => congrArg (fun z => τ (σ z)) (τ.symm_apply_eq.2 (sigma_preserves delta_x_expansion_sum c₀ k).symm).symm) (sigma_preserves delta_x_expansion_sum c₀)
      have := relation_M_transitive (relation_M_symmetric (approx_cong_mul congruent_mod_N_refl w_of_WEx_identity)) (W_Ex_zero_if_EE_eigen _ M0)
      rw [mul_one] at this
      simpa only [one_mul, mul_one] using approx_cong_mul w_of_WEx_identity (approx_cong_mul (congruent_mod_N_refl (A := u (3 * p ^ j))) this)
  have ackermann_bound_by_A := twist_gamma_conjugation g a_le_t_minus_invR_times_J_with_Q
  rw [map_mul _ _ a, lift_matches_truncation a3 k M0 (dvd_mul_left _ _) congruent_mod_N_refl, ← lift_matches_truncation ackermann_bound_by_A v1 M0 (dvd_mul_left _ _) v2, ← map_mul, ← mul_assoc,
    ← map_mul, γ.inv_mul, map_one, one_mul]

theorem continuity_axiom_from_height_axiom (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : continuity_axiom := fun D C p _ v y i η m n eta_pos => by
  by_contra! H
  choose x x1 c0_prime_bound H using fun k : ℕ => H _ (Nat.one_div_pos_of_nat (n := k))
  obtain ⟨j, hj⟩ := truncation_separates_points (p := p) (n := D.n) eta_pos
  have M0 := three_p_pow_j_pos (p := p) (j := j)
  have block_matrix_type := dvd_mul_right 3 (p ^ j)
  have d := dvd_mul_left (p ^ j) 3
  generalize 3 * p ^ j = M at M0 block_matrix_type d
  have := NeZero.mk M0.ne'
  have B := C.base M M0 block_matrix_type
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ k, ∃ c, C.θ M (x k) c ≠ 0 ∧ ∀ l, v.ν (proportional_entries_from (C.θ M) c (x k) l) ≤ 1 := fun k => by
    obtain ⟨c', n'⟩ := Function.ne_iff.1 (B.1.model.ne _ (x1 k))
    have : Nonempty (Fin (C.r M)) := ⟨c'⟩
    obtain ⟨c, h⟩ := Finite.exists_max fun c => v.ν (C.θ M (x k) c)
    exact ⟨c, v.ν.pos_iff.1 ((v.ν.pos n').trans_le (h c')), fun l => (map_div₀ v.ν _ _).trans_le (div_le_one_of_le₀ (h l) (v.ν.nonneg _))⟩
  obtain ⟨c₀, h0⟩ := (hyperfilter ℕ).eventually_exists_iff.1 (.of_forall max_bound_bounded_arithmetic_instances_3_2)
  have o : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => div_le_one_of_le₀ (le_add_of_nonneg_left k.cast_nonneg) (by positivity)
  have n' : ∀ k, C.θ 3 (x k) i ≠ 0 := fun k z => ((c0_prime_bound k i).trans_le (o k)).ne (by rw [z, div_self n]; simp)
  obtain ⟨_, ⟨_, ⟨γ, g, rfl⟩, rfl⟩, t⟩ := ultralimit v.ν (hyperfilter ℕ) (e := fun k => Sum.elim (proportional_entries_from (C.θ M) c₀ (x k)) (proportional_entries_from (C.θ 3) i (x k)))
    (Sum.rec (fun l => ⟨1, h0.mono fun k a => a.2 l⟩) fun l => ⟨_, .of_forall fun k => sub_le_iff_le_add.1
      ((v.ν.le_sub _ _).trans ((c0_prime_bound k l).le.trans (o k)))⟩) ((field_element_property (c₀ := c₀) M0 block_matrix_type m).image (Sum.elim · (proportional_entries_from (C.θ 3) i y))) fun z hz => by
      have e : z ∘ .inr = proportional_entries_from (C.θ 3) i y := funext fun l => sub_eq_zero.1 (by
        have := hz (X (.inr l) - MvPolynomial.C (proportional_entries_from (C.θ 3) i y l))
        simp only [map_sub, eval_X, eval_C] at this
        exact this (squeeze_zero (fun _ => v.ν.nonneg _) (fun k => (c0_prime_bound k l).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)))
      obtain ⟨γ, g, -, e'⟩ := box_sum_over_finite_set (c₀ := c₀) M0 block_matrix_type cn matrix_entry_bound_conjTranspose (fun P k => hz P (tendsto_const_nhds.congr' (h0.mono fun l a =>
        (v.ν.eq_zero.2 (k _ ⟨_, x1 l, a.1, n' l, rfl⟩)).symm))) m n e
      exact ⟨_, ⟨γ, g, e'⟩, e ▸ Sum.elim_comp_inl_inr z⟩
  have n1 : C.θ M (multiplicative_action_instance γ y) c₀ ≠ 0 := fun z => one_ne_zero (tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t (.inl c₀))
    (h0.mono fun k a => by simp [proportional_entries_from, z, a.1]))
  choose σ a a' s1 s2 cancellation_mod_three existence_bound_nat_param using fun k => H k _ (inv_mem g)
  have iterated_ack_right_bound := fun k => twist_gamma_conjugation g (s2 k)
  have e6_weight_finset := fun k => twist_gamma_conjugation g (cancellation_mod_three k)
  simp only [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, mul_inv_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one] at e6_weight_finset
  choose u u1 _ using id iterated_ack_right_bound
  choose w w_of_EE_identity _ using id e6_weight_finset
  obtain ⟨k₀, hk⟩ := ring_hom_agreement_on_vanishing_elements (hyperfilter ℕ) (f := fun k => (σ k (C.ζ M), matrix_int_to_zmod M (u k M), matrix_int_to_zmod M (w k M)))
    (((minpoly ℚ (C.ζ M)).rootSet_finite ℂ).prod Set.finite_univ) fun k => ⟨Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero B.2.isIntegral,
      (Polynomial.aeval_algHom_apply (σ k).toRingHom.toRatAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])⟩, trivial⟩
  simp only [Prod.mk.injEq] at hk
  obtain ⟨P, hP⟩ := joint_condition_transfer M0 block_matrix_type (w_of_EE_identity k₀) c₀
  obtain ⟨u', double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := C.inv _ _ _ _ (u1 k₀)
  obtain ⟨v', v1, v2⟩ := (hP (σ k₀) rfl _ (scaled_sum_in_lattice g m) n1).1 fun l => v.ν.eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq
    tendsto_const_nhds (eventual_property_implies_finite_dim_extension v.ν (l := hyperfilter ℕ) (e := fun k => Sum.elim (fun l => σ k (proportional_entries_from (C.θ M) c₀ (x k) l)) (proportional_entries_from (C.θ M) c₀ (x k)))
      (z := Sum.elim (fun l => σ k₀ (proportional_entries_from (C.θ M) c₀ (multiplicative_action_instance γ y) l)) (proportional_entries_from (C.θ M) c₀ (multiplicative_action_instance γ y))) (Sum.rec (fun l => (t (.inl l)).congr'
        (hk.mono fun k e => (s1 k _).symm.trans (congrArg v.ν ((map_sub _ _ _).trans (congrArg (_ - ·) ((σ k₀).symm_apply_eq.1
          (sigma_preserves ((C.ex M ((σ k).trans (σ k₀).symm) M0 block_matrix_type ((σ k₀).symm_apply_eq.2 e.1)).2 _ _ _ (C.mul _ _ _ _ _ _ _ (u1 k) double_submodule_via_product)
            (relation_M_transitive (approx_cong_mul congruent_mod_N_refl (congruent_mod_N_iff_map_zmod.2 e.2.1)) (triple_product_of_t_minus_one_is_zero M M0))) c₀ l))))))) fun l => t (.inl l)) (P l))
    ((hk.and h0).mono fun k e => by
      simp only [(hP (σ k) e.1.1 _ (x1 k) e.2.1).2 ⟨_, w_of_EE_identity k, congruent_mod_N_iff_map_zmod.2 e.1.2.2⟩ l, zero_sub, v.ν.map_neg]))
  have e := (lift_matches_truncation (e6_weight_finset k₀) (w_of_EE_identity k₀) M0 d congruent_mod_N_refl).trans (lift_matches_truncation (iterated_ack_right_bound k₀) v1 M0 d v2).symm
  rw [map_mul, map_mul, map_mul, map_mul, ((γ.isUnit.map over_implies).map (gamma_existence_2 j)).mul_right_inj, ((γ⁻¹.isUnit.map over_implies).map (gamma_existence_2 j)).mul_left_inj] at e
  obtain ⟨k, k', l⟩ := existence_bound_nat_param k₀
  exact (hj _ _ e k k').not_ge l

end almost_complex_lattice_automorphic.p_adic_galois_framework.M
