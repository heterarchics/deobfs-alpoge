import Proofs.uniform_bounded_prop

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.equivariant_pair_congruence
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.W Matrix Module almost_complex_lattice_automorphic.L Filter
open almost_complex_lattice_automorphic.Lie (Sub)

variable {n c₀ : ℕ} {L : structure_alt_jac n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
local notation3 "∀* "(...)", "r:(scoped p => Filter.Eventually p (hyperfilter ℕ : Filter ℕ)) => r
section
variable {q : (ℕ → ℂ) →+* K} {hs : Function.Surjective q} {hq : ∀ a b, q a = q b ↔ ∀* k, a k = b k}
  {O : ℕ → ValuationSubring ℂ} {β : ℕ → ℂ}
set_option maxHeartbeats 800000 in
include hs hq in
theorem local_existence_power (over_morphism_component_properties : cartan_criterion_group_invariant_lie_adjoint_and_bilinear_forms) {J} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {U : ℕ → theta_function_properties_trace_identities_and_valuation_bounds n ℂ} (d : ∀ k, Loc L ι c₀ (O k) (β k) (U k)) (s : ∀ k, idempotent_projection_transfer (d k))
    (hQ : ∀ r : ℚ, ∀* k, β k * r ∈ O k) : ∃ k, good_action_structure L (O k) (β k ^ (k + 1)) (U k) := by_contra fun h => by
  simp only [good_action_structure, not_exists, not_forall] at h
  choose x x1 c0_prime_bound n0_times_c0_cubed_bound using h
  have hβ := fun k => (d k).teichm_ller_lift.1
  have z : ∀ k, β k ≠ 0 := fun k z => n0_times_c0_cubed_bound k fun i => by simp [z]
  have := charZero_of_injective_ringHom (q.comp (Pi.constRingHom ℕ ℂ)).injective
  have := integrality_transfer_through_injective_map hs
  replace hQ : ∀ r : ℚ, (r : K) ∈ ring hs hq hβ := fun r =>
    ⟨_, ⟨1, by simpa using hQ r⟩, map_ratCast (q.comp (Pi.constRingHom ℕ ℂ)) r⟩
  have := charZero_of_injective_ringHom ((IsLocalRing.residue _).comp ((Rat.castHom K).codRestrict _ hQ)).injective
  have s1 : ∀ {M : Type} [MulAction ℂ M] k j (a : M), β k • β k ^ j • a = β k ^ (j + 1) • a := fun k j a => by
    rw [pow_succ', mul_smul]
  refine (E_implies (hs := hs) (hq := hq) (hβ := hβ) (x := x)).not.2 (fun ⟨j, h⟩ => ?_) fun i => by_contra fun ht => ht ?_
  · obtain ⟨k, a, b⟩ := (h.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop j))).exists
    exact n0_times_c0_cubed_bound k fun i => infl_bound_via hβ (Nat.le_succ_of_le b) (a i)
  choose 𝔱 t1 t2 sum_bounded_by_next_growth using fun k => (d k).tor.2.2
  choose f f1 f2 using fun k => span_has_finite_basis (S := {z ∈ (d k).Z | bounded_representation_data c₀ (ad L ℂ z)}) ⟨zero_mem _, by
    rw [bounded_representation_data, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [ad_zero_simultaneous_diagonalization_lie]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : vec_2 n K →ₗ[K] Matrix ι ι K, ∀ y, ρ (u q y) = q_map_matrix_ring_hom q fun k => (d k).ρ (y k) :=
    ⟨Fintype.linearCombination K fun p => q_map_matrix_ring_hom q fun k => (d k).ρ (Pi.single p 1), fun y => (q_map_sum_smul_compat q y _).trans
      (congrArg _ (funext fun k => by simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']))⟩
  let g : (∀ k, (d k).Γ) →* GL (Fin n) K × GL ι K := .prod
    (MonoidHom.toHomUnits ⟨⟨fun γ => q_map_matrix_ring_hom q fun k => (γ k).1.1, map_one (q_map_matrix_ring_hom q)⟩, fun _ _ => map_mul (q_map_matrix_ring_hom q) _ _⟩)
    (MonoidHom.toHomUnits ⟨⟨fun γ => q_map_matrix_ring_hom q fun k => (γ k).1.2, map_one (q_map_matrix_ring_hom q)⟩, fun _ _ => map_mul (q_map_matrix_ring_hom q) _ _⟩)
  refine one_mul (u q x i) ▸ ultralimit (hs := IsLocalRing.residue_surjective) over_morphism_component_properties left_kernel_of_one_minus_eps hQ ht (c₀ := c₀) ⟨approx_star hs (d · |>.Z),
    approx_star hs (d · |>.𝔢), approx_star hs (d · |>.𝔰), fun χ => q_map_matrix_ring_hom q fun k => (d k).e χ, ρ, g.range, ⟨⟨ultraproduct_preserves_property_L hq (d · |>.det_derivative_projected_exponential.at_5.1),
      ultraproduct_preserves_property_L hq (d · |>.det_derivative_projected_exponential.at_5.2.1), ultraproduct_preserves_property_L hq (d · |>.det_derivative_projected_exponential.at_5.2.2.1), (iterated_ack5_lower_bound (d · |>.det_derivative_projected_exponential.at_5.2.2.2)).trans equiv_preserves_join.ge⟩,
      ?_, ?_, (u_q_surjective hs).forall.2 fun a => ?_⟩, ⟨.map _ ⟨⟨fun χ => funext fun k => (d k).tor.1.idem χ, fun χ ψ e =>
        funext fun k => (d k).tor.1.ortho e⟩, funext fun k => (Finset.sum_apply k _ _).trans (d k).tor.1.complete⟩,
      fun χ => (congrArg (entries_in_ring _) (one_smul K _)).mpr <| matrix_ultraproduct_valuation_ring_iff.2 ⟨1, .of_forall fun k => (pow_one (β k)).symm ▸ (d k).tor.2.1 χ⟩, approx_star hs 𝔱,
      iterated_ack5_lower_bound t1, ?_, ?_⟩, ⟨one_mem _, ?_⟩, ⟨?_, ?_⟩, ?_⟩ (show weight_lattice_closure _ (fun γ : g.range => γ.1.2.1) (ρ '' approx_star hs U)
        from fun W => ?_) _ ⟨x, .of_forall x1, rfl⟩ ?_ i
  · rw [equiv_preserves_join, equiv_preserves_join]
    constructor <;> rintro _ ⟨a, p, rfl⟩
    exacts [(ultraproduct_dependence_iff hq).2 (p.mono fun k => (d k).det_derivative_projected_exponential.mapped_G_satisfies_condition.1 _), (ultraproduct_dependence_iff hq).2 (p.mono fun k => (d k).det_derivative_projected_exponential.mapped_G_satisfies_condition.2 _)]
  · rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => f2 k _ ((d k).det_derivative_projected_exponential.int m)).choice
    rw [← (u_expansion hq (x := ∑ i, (c · i) • (f · i))).2 (e.mono fun k a =>
      (Finset.sum_apply k _ fun i => (c · i) • (f · i)).trans a), map_sum]
    refine sum_mem fun i _ => map_smulₛₗ (u q) _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, .of_forall fun k => (f1 k i).1, rfl⟩, (congrArg (bounded_representation_data c₀) (ad_q_map_compat q (f · i))).mpr ?_⟩)
    exact (aeval_commutes_with_ring_hom_killing_form_and_lie_extension (q_map_matrix_ring_hom q) (fun k => ad L ℂ (f k i)) (over_implies c₀)).trans ((congrArg (q_map_matrix_ring_hom q) (funext fun k =>
      (aeval_commutes_with_ring_hom_killing_form_and_lie_extension (Pi.evalRingHom (fun _ => sq_matrix n ℂ) k) (fun k => ad L ℂ (f k i)) _).symm.trans (f1 k i).2)).trans (map_zero _))
  · rw [equiv_preserves_join, equiv_preserves_join, ultraproduct_dependence_iff hq, ultraproduct_dependence_iff hq]
    exact fun p => p.mono fun k => (d k).det_derivative_projected_exponential.fx _
  · rintro _ ⟨a, p, rfl⟩ c
    exact ⟨a, ((ultraproduct_dependence_iff hq).1 c).mp (p.mono fun k => t2 k _), rfl⟩
  · rw [equiv_preserves_join]
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sum_bounded_by_next_growth k _ m)).choice
    exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨u q c, (q_map_sum_smul_compat q c _).trans (((matrix_ultraproduct_injective hq).2 e).trans (ad_q_map_compat q a).symm)⟩
  · rintro _ ⟨y, p, rfl⟩ h
    choose a a1 a2 a3 using fun k => exists_integral_point_in_submodule (O := O k) LinearMap.id (fun _ h => h) (d k).𝔢
      (dotProductBilin ℂ ℂ (y k) ∘ₗ (transpose_relation L ℂ).mulVecLin)
    obtain ⟨j, r⟩ := mem_ultraproduct_valuation_ring_iff.1 (bilinear_form_q_map_compat q y a ▸ h _ ⟨a, .of_forall a1, rfl⟩ (E_implies.2 ⟨0, .of_forall (by simpa using a2)⟩))
    exact (congrArg (monotone_predicate_le _) (one_smul K _)).mpr <| E_implies.2 ⟨j + 1, p.mp (r.mono fun k v w => s1 k j (y k) ▸ (d k).teichm_ller_lift.2 _
      (Submodule.smul_mem _ _ w) fun b m l => smul_dotProduct (β k ^ j) (y k) _ ▸ a3 k _ v b m l)⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, r, rfl⟩ e
    rw [hρ, hρ, matrix_ultraproduct_injective hq] at e
    exact (u_expansion hq).2 (e.mp (r.mp (p.mono fun k v w => (d k).rep.1 v w)))
  · rintro _ ⟨y, p, rfl⟩
    rw [one_smul, hρ]
    have v := fun j => p.mono fun k w => (d k).rep.2 _ (Submodule.smul_mem _ (β k ^ j) w)
    simp only [map_smul, s1] at v
    refine ⟨?_, fun h => (E_implies.1 h).elim fun j r => matrix_ultraproduct_valuation_ring_iff.2 ⟨j + 1, r.mp ((v j).mono fun k w => w.2.1)⟩, fun h => ?_⟩
    · rintro _ ⟨b, r, rfl⟩
      rw [Lie.commutator_x, ad_q_map_vec_mul_compat, hρ, hρ, ← map_mul, ← map_mul, ← map_sub, matrix_ultraproduct_injective hq]
      exact r.mp (p.mono fun k w => ((d k).rep.2 _ w).1 _)
    choose A a1 a2 a3 using fun k => exists_integral_point_in_submodule (O := O k) (κ := ι × ι) (LinearMap.pi fun p => entryLinearMap ℂ ℂ p.1 p.2)
      (fun _ h => Matrix.ext fun i j => congrFun h (i, j)) ((U k).map (d k).ρ)
      (traceLinearMap ι ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ ((d k).ρ (y k)))
    choose a a1 e using a1
    obtain rfl := funext e
    have := h _ ⟨a, .of_forall a1, rfl⟩
    rw [hρ, q_map_trace_mul_compat] at this
    obtain ⟨j, r⟩ := mem_ultraproduct_valuation_ring_iff.1 (this (matrix_ultraproduct_valuation_ring_iff.2 ⟨0, .of_forall fun k i j => mul_mem (pow_mem (hβ k) 0) (a2 k (i, j))⟩))
    exact matrix_ultraproduct_valuation_ring_iff.2 ⟨j + 1, r.mp ((v j).mono fun k w r => w.2.2 fun b m l => by
      rw [smul_mul_assoc, trace_smul]; exact a3 k _ r _ ⟨b, m, rfl⟩ fun p => l p.1 p.2)⟩
  · rintro _ ⟨γ, rfl⟩
    have v := fun k => (d k).grp _ (γ k).2
    refine ⟨matrix_ultraproduct_valuation_ring_iff.2 ⟨0, .of_forall (by simpa using fun k => (v k).1)⟩,
      matrix_ultraproduct_valuation_ring_iff.2 ⟨0, .of_forall (by simpa using fun k => (v k).2.1)⟩, ?_⟩
    rintro _ ⟨y, p, rfl⟩
    change q_map_matrix_ring_hom q _ *ᵥ _ ∈ _ ∧ (_ → q_map_matrix_ring_hom q _ *ᵥ _ ∈ _) ∧ q_map_matrix_ring_hom q _ * _ = ρ (q_map_matrix_ring_hom q _ *ᵥ _) * q_map_matrix_ring_hom q _
    rw [q_map_matrix_vec_mul_compat, hρ, hρ, equiv_preserves_join, star_mem_x hq, star_mem_x hq, star_mem_x hq, ← map_mul, ← map_mul, matrix_ultraproduct_injective hq, ← Ultrafilter.eventually_imp,
      ← eventually_and, ← eventually_and]
    exact p.mono fun k => (v k).2.2 _
  · obtain ⟨e, e1, e2⟩ := theta_image_set (ring hs hq (β := 1) fun k => one_mem (O k)) LinearMap.id (fun _ h => h) W
    obtain ⟨E, hE⟩ : ∃ E, q_map_matrix_ring_hom q E = (of e)ᵀ := (hs.comp_left.comp_left (of e)ᵀ).elim fun E r =>
      ⟨fun k => of fun i j => E i j k, Matrix.ext (congrFun₂ r)⟩
    have v : ∀ w, q_map_matrix_ring_hom q E *ᵥ w = ∑ p, w p • e p := fun w => hE ▸ (mulVec_transpose _ _).trans (vecMul_eq_sum _ _)
    have v1 := fun w => (v w).symm ▸ sum_mem fun p _ => W.smul_mem (w p) (e1 p).1
    have v2 := fun w m => (v w).trans (e2 w m).symm
    obtain ⟨_, residue_field_alg_instance⟩ := (matrix_ultraproduct_valuation_ring_iff (hs := hs) (hq := hq) (β := 1) (hβ := fun k => one_mem (O k)) (X := E)).1
      (by rw [hE]; exact fun i j => (e1 j).2 i)
    simp only [Pi.one_apply, one_pow, one_smul] at residue_field_alg_instance
    have k : ∀ X, (1 - q_map_matrix_ring_hom q E) * q_map_matrix_ring_hom q X * q_map_matrix_ring_hom q E = q_map_matrix_ring_hom q ((1 - E) * X * E) := fun X => by
      rw [map_mul, map_mul, map_sub, map_one]
    refine ⟨_, matrix_ultraproduct_valuation_ring_iff.2 ⟨0, by simpa using residue_field_alg_instance⟩, v1, v2, g.rangeRestrict_surjective.comp_left.forall.2 fun σ a => ?_⟩
    rintro _ ⟨_, ⟨y, p, rfl⟩, rfl⟩ l
    rw [hρ] at l ⊢
    obtain ⟨j, l⟩ := matrix_ultraproduct_valuation_ring_iff.1 l
    rw [k]
    refine (convergent_seq_iff_eventually_in_lattice z).2 fun j' => ?_
    filter_upwards [p, l, residue_field_alg_instance, (matrix_ultraproduct_injective hq (X := E * E)).1 ((map_mul _ _ _).trans (ext_iff_mulVec.2 fun w =>
      (mulVec_mulVec _ _ _).symm.trans (v2 _ (v1 w)))), cofinite_forall_swap (P := fun k (γ : (d k).Γ) => ∃ i,
        (1 - E k) * ((σ i k)⁻¹ * γ).1.2.1 * E k ∈ submatrix_2 (O k) (pow_ne_zero (j + 1 + j') (z k)) ∧
        (1 - E k) * (γ⁻¹ * σ i k).1.2.1 * E k ∈ submatrix_2 (O k) (pow_ne_zero (j + 1 + j') (z k))) fun γ => by
      obtain ⟨i, a⟩ := a (g.rangeRestrict γ)
      simp only [Function.comp, ← map_inv, ← map_mul] at a
      exact (((convergent_seq_iff_eventually_in_lattice z).1 ((congrArg (smul_degree_class _) (k fun k => (((σ i)⁻¹ * γ) k).1.2)).mp a.1) _).and ((convergent_seq_iff_eventually_in_lattice z).1
        ((congrArg (smul_degree_class _) (k fun k => ((γ⁻¹ * σ i) k).1.2)).mp a.2) _)).mono fun k a => ⟨i, a⟩] with k p l residue_field_alg_instance exp_decay_factor a i j₁
    have := s k _ _ _ residue_field_alg_instance exp_decay_factor (σ · k) a _ (Submodule.smul_mem _ _ p) (map_smul (d k).ρ _ _ ▸ l) i j₁
    rw [map_smul, s1, mul_smul_comm, smul_mul_assoc, pow_add _ _ j', Matrix.smul_apply, smul_eq_mul, map_mul, map_mul] at this
    exact lt_of_mul_lt_mul_left' this
  rintro _ ⟨a, p, rfl⟩ h
  exact bilinear_form_q_map_compat q x a ▸ mem_ultraproduct_valuation_ring_iff.2 ((E_implies.1 h).imp fun j r => r.mp (p.mono fun k v w => by
    simpa [mulVec_smul] using c0_prime_bound k _ (Submodule.smul_mem _ (β k ^ j) v) w))
end
theorem uniform_factorial_bound_equivariant_pair_congruence (over_morphism_component_properties : cartan_criterion_group_invariant_lie_adjoint_and_bilinear_forms) (left_kernel_of_one_minus_eps : (special_mu_set L).Nonempty) : ∃ c : ℕ, ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), idempotent_projection_transfer d →
    good_action_structure L O ((c.factorial * β) ^ c) U := by_contra fun h => by
  simp only [not_exists, not_forall] at h
  choose O β U d s h using fun k => h (k + 1)
  refine (local_existence_power (q := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (hs := Quotient.mk_surjective) (hq := fun _ _ => Germ.coe_eq)
    over_morphism_component_properties left_kernel_of_one_minus_eps.choose_spec (fun k => up (d k) (natCast_mem _ (k + 1).factorial)) (fun k => (s k).up _) fun r => Nat.hyperfilter_le_atTop
        ((eventually_ge_atTop r.den).mono fun k l => ?_)).elim h
  obtain ⟨m, e⟩ := Nat.dvd_factorial r.den_pos (Nat.le_succ_of_le l)
  rw [e, show ((r.den * m : ℕ) : ℂ) * β k * r = m * β k * r.num by
    rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]; push_cast; ring]
  exact mul_mem (mul_mem (natCast_mem _ _) (d k).teichm_ller_lift.1) (intCast_mem _ _)

theorem bounded_degree_bound_property_equivariant_pair_congruence.mono {F G : ℕ → ℕ} (h : bounded_degree_bound_property_equivariant_pair_congruence F) (l : F ≤ G) : bounded_degree_bound_property_equivariant_pair_congruence G := fun n L ι _ _ c₀ R b h1 h2 h3 h4 left_kernel_of_one_minus_eps =>
  (h n L ι c₀ R b h1 h2 h3 h4 left_kernel_of_one_minus_eps).imp fun _ p => ⟨p.1.trans (l R), p.2⟩
theorem composition_satisfies_property_equivariant_pair_congruence (over_morphism_component_properties : cartan_criterion_group_invariant_lie_adjoint_and_bilinear_forms) (v2 : fast_growing_bounds_algebraic.K.gl_lift_valuation_cover) {F : ℕ → ℕ} (lF : id ≤ F) (relation_monotone_zero_level : uniform_property F) : bounded_degree_bound_property_equivariant_pair_congruence (A 1 ∘ F) :=
    fun n L ι _ _ c₀ R b h1 h2 h3 h4 left_kernel_of_one_minus_eps => by
  obtain ⟨c, h⟩ := uniform_factorial_bound_equivariant_pair_congruence (ι := ι) (c₀ := c₀) over_morphism_component_properties left_kernel_of_one_minus_eps
  refine ⟨_, le_rfl, fun O β U d s x p q i => by_contra fun t => t ?_⟩
  exact v2 _ _ O c (b.trans (lF R)) (relation_monotone_zero_level n L ι c₀ R b h1 h2 h3 h4) (fun x y u u' a a' m => pair_conditions_equivalent.2 ((pair_conditions_equivalent.1 m).lift_mul_invariance
    ((O.valuation_le_one_iff _).1 a.le) ((O.valuation_le_one_iff _).1 a'.le))) (fun β _ y m => by
      obtain ⟨U, d, s, x, p, q, i, rfl : y = _⟩ := pair_conditions_equivalent.1 m
      exact h O β U _ s x p q i) β d.teichm_ller_lift.1 _ (pair_conditions_equivalent.2 ⟨U, d, fun _ z _ => integral_closure_via_factorization _ (restricted_group_preserves_property s) z t, x, p, q, i, rfl⟩)
theorem lambda_slope (k : ℕ) : id ≤ A k := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k
theorem jacobson_property_holds (over_morphism_component_properties : cartan_criterion_group_invariant_lie_adjoint_and_bilinear_forms) (v2 : fast_growing_bounds_algebraic.K.gl_lift_valuation_cover) {F : ℕ → ℕ} (g : fast_growing_structure F) (relation_monotone_zero_level : uniform_property F) : bounded_degree_bound_property_equivariant_pair_congruence (iterate_99 F) :=
  have lF : id ≤ F := (lambda_slope 9).trans g.le
  (composition_satisfies_property_equivariant_pair_congruence over_morphism_component_properties v2 lF relation_monotone_zero_level).mono fun R => ((lambda_slope 8 _).trans (g.le (F R))).trans ((Function.id_le_iterate_of_id_le lF 97 _).trans_eq
    (Function.iterate_add_apply F 97 2 R).symm)

end fast_growing_bounds_algebraic.equivariant_pair_congruence
