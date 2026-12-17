import Proofs.integral_matrix_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.intertwining_algebraic_properties
open Matrix lie_adjoint_and_bilinear_forms Topology
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct)

theorem iterated_power_tower_bounded_height_finiteness {R : Type} [Monoid R] {φ ψ a b c : R} (h : φ * a = b * φ) (k : ψ * b = c * ψ) : ψ * φ * a = c * (ψ * φ) := by
  rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]
theorem sc_inv_lam_pow_c {R : Type} [Monoid R] {χ : Rˣ} {a b : R} (h : χ.1 * a = b * χ.1) : χ⁻¹.1 * b = a * χ⁻¹.1 := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, Units.mul_inv_cancel_right]
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ} {c₁ c₂ c₃ : compatible_data y U ρ i}
section
variable {K : Type} [Field K] [CharZero K] {φ ψ : matrix_over g K}
theorem intertwine_refl : intertwiner_property c₁ c₁ (1 : matrix_over g K) := ⟨fun _ _ => by rw [one_mul, mul_one], fun _ _ => by rw [one_mul, mul_one]⟩
theorem intertwine_mul (h : intertwiner_property c₁ c₂ φ) (k : intertwiner_property c₂ c₃ ψ) : intertwiner_property c₁ c₃ (ψ * φ) :=
  ⟨fun x m => iterated_power_tower_bounded_height_finiteness (h.1 x m) (k.1 x m), fun b m => iterated_power_tower_bounded_height_finiteness (h.2 b m) (k.2 b m)⟩
theorem intertwine_inverse {χ : (matrix_over g K)ˣ} (h : intertwiner_property c₁ c₂ χ.1) : intertwiner_property c₂ c₁ χ⁻¹.1 := ⟨fun x m => sc_inv_lam_pow_c (h.1 x m), fun b m => sc_inv_lam_pow_c (h.2 b m)⟩
theorem intertwine_rational_map {φ : matrix_over g ℚ} (h : intertwiner_property c₁ c₂ φ) : intertwiner_property c₁ c₂ (semiconj_map K φ) :=
  ⟨fun x m => (map_mul _ _ _).symm.trans ((congrArg (semiconj_map K) (h.1 x m)).trans (map_mul _ _ _)),
    fun x m => (map_mul _ _ _).symm.trans ((congrArg (semiconj_map K) (h.2 x m)).trans (map_mul _ _ _))⟩
theorem intertwine_linear_map (h : intertwiner_property c₁ c₂ φ) (f : K →ₗ[ℚ] ℚ) : intertwiner_property c₁ c₂ (φ.map f) :=
  ⟨fun x m => (right_mul_map_phi_commutes f _ φ).symm.trans ((congrArg (·.map f) (h.1 x m)).trans (map_mul_coe_commute f _ φ)),
    fun x m => (right_mul_map_phi_commutes f _ φ).symm.trans ((congrArg (·.map f) (h.2 x m)).trans (map_mul_coe_commute f _ φ))⟩
theorem intertwine_action_commute (h : intertwiner_property c₁ c₂ φ) {x} (m : x ∈ ultrametric_bounded_ultrametric_germ_davenport U K) : φ * block_embed c₁.ρ' K x = block_embed c₂.ρ' K x * φ := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨x, m, rfl⟩ := m; rw [representation_to_matrix_rational, representation_to_matrix_rational]; exact h.1 x m
  | zero => simp
  | add _ _ _ _ a b => rw [map_add, map_add, mul_add, add_mul, a, b]
  | smul c _ _ a => rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, a]
theorem existence_of_commuting_projection {T φ : matrix_over g ℚ} (h : trace_equality_condition c₁ c₂ T φ) (k : intertwiner_property c₂ c₁ ψ) : (ψ * semiconj_map K φ).trace = (ψ * semiconj_map K T).trace := matrix_eq_of_map_linear_eq fun f => by
  have t : ∀ M : matrix_over g K, f M.trace = (M.map f).trace := fun M => map_sum f _ _
  rw [t, t, right_mul_map_phi_commutes, right_mul_map_phi_commutes, h.2 _ (intertwine_linear_map k f)]
theorem action_membership {x} (m : x ∈ ultrametric_bounded_ultrametric_germ_davenport U K) : block_embed ρ K x ∈ A_j_is_valid_bound K (trivial_at_other_places U ρ i) :=
  (Submodule.span_le (p := (A_j_is_valid_bound K (trivial_at_other_places U ρ i)).toSubmodule.comap (block_embed ρ K))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), (representation_to_matrix_rational ρ K x).symm⟩) m
theorem integral_element_map_preservation {A : Subalgebra ℚ (matrix_over g ℚ)} {a} (h : a ∈ is_idempotent_adjoint_compatible A) : semiconj_map K a ∈ is_idempotent_adjoint_compatible (A_j_is_valid_bound K A) := ⟨Algebra.subset_adjoin ⟨a, h.1, rfl⟩,
  fun _ m => commute_with_adjoin_element m (by rintro _ ⟨b, m, rfl⟩; rw [← map_mul, h.2 b m, map_mul])⟩
theorem integral_element_linear_map {A : Subalgebra ℚ (matrix_over g ℚ)} (h : φ ∈ is_idempotent_adjoint_compatible (A_j_is_valid_bound K A)) (f : K →ₗ[ℚ] ℚ) : φ.map f ∈ is_idempotent_adjoint_compatible A :=
  ⟨span_dual_characterization.1 ((base_change_subalgebra_to_submodule A).le h.1) f, fun a m => by rw [← map_mul_coe_commute, h.2 _ (Algebra.subset_adjoin ⟨a, m, rfl⟩), right_mul_map_phi_commutes]⟩
end
variable {l m : ℕ} [Fact l.Prime] {n n' χ : matrix_over g ℚ_[l]}
variable (c₁ c₂ n) in
def bounded_commuting_family : Prop := (∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, n * semiconj_map _ b = semiconj_map _ b * n) ∧
  ∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l], n * block_embed ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) = block_embed ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n
theorem commutation_with_action (c : compatible_data y U ρ i) {x} (h : x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l]) : (c.V l).1 * block_embed ρ _ ((c.w l)⁻¹.1 *ᵥ x) = block_embed c.ρ' _ x * (c.V l).1 := by
  rw [(c.commutation_with_action l _ (c.commutation_with_action l x h).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec]
theorem bounded_of_succ (h : intertwiner_property c₁ c₂ χ) : bounded_commuting_family c₁ c₂ ((c₂.V l)⁻¹.1 * (χ * (c₁.V l).1)) :=
  ⟨fun b m => iterated_power_tower_bounded_height_finiteness (iterated_power_tower_bounded_height_finiteness (c₁.vb l b m) (h.2 b m)) (sc_inv_lam_pow_c (c₂.vb l b m)), fun _ m => iterated_power_tower_bounded_height_finiteness (iterated_power_tower_bounded_height_finiteness (commutation_with_action c₁ m) (intertwine_action_commute h m)) (sc_inv_lam_pow_c (commutation_with_action c₂ m))⟩
theorem up (h : bounded_commuting_family c₁ c₂ n) : intertwiner_property c₁ c₂ ((c₂.V l).1 * (n * (c₁.V l)⁻¹.1)) := ⟨fun x m => by
  have m' : (fun j => (x j : ℚ_[l])) ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l] := Submodule.subset_span ⟨x, m, rfl⟩
  have := iterated_power_tower_bounded_height_finiteness (iterated_power_tower_bounded_height_finiteness (sc_inv_lam_pow_c (commutation_with_action c₁ m')) (h.2 _ m')) (commutation_with_action c₂ m')
  rwa [representation_to_matrix_rational, representation_to_matrix_rational] at this, fun b m => iterated_power_tower_bounded_height_finiteness (iterated_power_tower_bounded_height_finiteness (sc_inv_lam_pow_c (c₁.vb l b m)) (h.1 b m)) (c₂.vb l b m)⟩
theorem bounded_commuting_family.block_embed (h : bounded_commuting_family c₁ c₂ n) {x} (m : x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l]) : n * block_embed ρ _ x = block_embed ρ _ ((c₂.w l)⁻¹.1 *ᵥ (c₁.w l).1 *ᵥ x) * n := by
  rw [← h.2 _ (c₁.commutation_with_action l x m).1.1, mulVec_mulVec, Units.inv_mul, one_mulVec]
variable (u : submodule_extension_structure y U ρ τ i) (z : algebraic_conditions U ρ τ i) (m0 : 0 < m)
include u
theorem identity_in_set : i ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i := by
  rintro _ (rfl | ⟨x, m, rfl⟩)
  exacts [rfl, (u.im.2.2 x m).symm]
theorem log2_color_count (h : bounded_commuting_family c₁ c₂ n) (e : n * n' = 1) : ∀ a ∈ quadratic_form_bound_span U ρ i m l, n * a * n' ∈ quadratic_form_bound_span U ρ i m l := by
  rintro _ (rfl | ⟨x, ⟨a, b⟩, rfl⟩)
  · exact .inl (by rw [h.1 i (identity_in_set u), mul_assoc, e, mul_one])
  exact .inr ⟨_, ⟨(c₂.commutation_with_action l _ (c₁.commutation_with_action l x a).1.1).1.2, matrix_vec_mul_preserves_subring (c₂.int l).2.2 (matrix_vec_mul_preserves_subring (c₁.int l).2.1 b)⟩, by
    simp only [mul_smul_comm, smul_mul_assoc, h.block_embed a, mul_assoc, e, mul_one]⟩
include z m0
omit u in
theorem lift_zero_mem (h : bounded_commuting_family c₁ c₂ n) : n ∈ Algebra.adjoin ℚ_[l] (quadratic_form_bound_span U ρ i m l) := let ⟨_, _, d⟩ := z.dA
  (z.log2_color_count m l m0).ge (d.centralizing_element_in_base_change fun b c => h.1 b fun a k => c a (Algebra.subset_adjoin k))
theorem trace_JAJA {χ : (matrix_over g ℚ_[l])ˣ} (h : intertwiner_property c₁ c₂ χ.1) : seminorm_structure (quadratic_form_bound_span U ρ i m l) ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 :=
  have e : ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 * ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 = 1 := by
    rw [← Units.val_mul, Units.val_eq_one]; group
  ⟨lift_zero_mem z m0 (bounded_of_succ h), lift_zero_mem z m0 (bounded_of_succ (intertwine_inverse h)), e, fun a k => ⟨log2_color_count u (bounded_of_succ h) e a k, log2_color_count u (bounded_of_succ (intertwine_inverse h)) (mul_eq_one_comm.1 e) a k⟩⟩
theorem adjoin_membership_iff_intertwining : n ∈ is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] (quadratic_form_bound_span U ρ i m l)) ↔ bounded_commuting_family c₁ c₁ n := by
  refine ⟨fun h => ?_, fun h => ⟨lift_zero_mem z m0 h, fun a k => commute_with_adjoin_element k ?_⟩⟩
  · rw [z.log2_color_count m l m0] at h
    exact ⟨fun b k => commute_with_adjoin_element h.1 (by rintro _ ⟨a, m, rfl⟩; rw [← map_mul, commute_with_adjoin_element m k, map_mul]),
      fun x k => (h.2 _ (action_membership (c₁.commutation_with_action l x k).1.2)).symm⟩
  rintro _ (rfl | ⟨x, ⟨a, -⟩, rfl⟩)
  · exact (h.1 i (identity_in_set u)).symm
  rw [mul_smul_comm, smul_mul_assoc, h.block_embed a, mulVec_mulVec, Units.inv_mul, one_mulVec]

omit u z m0 in
theorem uniform_algebraic_conditions_hold (matrix_int_to_zmod : uniform_algebraic_conditions) (div_p_in_V : valuation_power_of_prime) (index_to_variable : arith_frob_at_existence) : bounded_finite_fiber_structure := fun D g => ⟨Fintype.card (Fin (Fintype.card (fin_g_coproduct g)) → Fin (Fintype.card (fin_g_coproduct g) + 1)) +
    Fintype.card (fin_g_coproduct g), fun y U ρ τ i m M G l _ iterated_schwartz_lemma_alg_closed => by
  have u := G.un
  have z := (matrix_int_to_zmod D g).choose_spec y U ρ τ i u
  have e := z.log2_color_count m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := existence_orthogonal_idempotent_decomposition (Algebra.adjoin ℚ_[l] (quadratic_form_bound_span U ρ i m l))
  have L : bounded_valuation_data (quadratic_form_bound_span U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.quarter_min⟩, 0, fun o k =>
    matrix_integral_at_zero_level.2 ((Submonoid.closure_le (S := (p_adic_integer_matrix_subring l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r matrix_entry_bound_conjTranspose c₁ c₂ T φ ⟨χ, a, b, b'⟩ epsilon_M pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.zmod_char_group_homomorphism
    let S : Setoid (compatible_data y U ρ i) := ⟨fun c c' => ∃ χ : (matrix_over g ℚ_[l])ˣ, intertwiner_property c c' χ.1, fun _ => ⟨1, intertwine_refl⟩, fun ⟨_, h⟩ => ⟨_, intertwine_inverse h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, intertwine_mul h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (semiconj_map ℚ_[l]).toMonoidHom φ, intertwine_rational_map k⟩] at h₁ h
    obtain ⟨a, admissible_from_relation, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (trace_JAJA u z G.pos (hχ c₂)) (trace_JAJA u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.option_condition l iterated_schwartz_lemma_alg_closed k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.option_condition l iterated_schwartz_lemma_alg_closed k₂)) (c₂.int l).1.2⟩
    convert intertwine_mul (intertwine_mul (intertwine_inverse h₁) (hχ c₂)) (up ((adjoin_membership_iff_intertwining (c₁ := c₂) u z G.pos).1 admissible_from_relation)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have max_bound_bounded_arithmetic_instances_3_2 := (adjoin_membership_iff_intertwining u z G.pos).2 (bounded_of_succ (intertwine_mul (intertwine_rational_map pr.1) (intertwine_inverse a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.dual_rep (G.option_condition l iterated_schwartz_lemma_alg_closed) max_bound_bounded_arithmetic_instances_3_2 (fun v mv inv_apply_2 => by
    have := existence_of_commuting_projection pr (intertwine_mul (intertwine_inverse a) (up ((adjoin_membership_iff_intertwining (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem inv_apply_2 (c₁.int l).1.2)) b') (epsilon_M.lift_zero_mem _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at max_bound_bounded_arithmetic_instances_3_2 n ⊢
    obtain ⟨P⟩ := (index_to_variable l).1
    have c : Continuous fun x : matrix_over g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := dense_range_linear_functional_approximation (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := integral_element_linear_map (e ▸ max_bound_bounded_arithmetic_instances_3_2) f
    have m₁ := e ▸ integral_element_map_preservation (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.div_p_in_V (G.option_condition l iterated_schwartz_lemma_alg_closed) P j m₁ n₀ fun a k a0 => by
      rw [show (semiconj_map ℚ_[l] (x.map f)).map P.j = semiconj_map ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine div_p_in_V r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (matrix_entry_bound_conjTranspose _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := trace_degree_formula (I.pm j)
    refine ⟨t, (q t _ max_bound_bounded_arithmetic_instances_3_2.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (fin_g_coproduct g))
    (Fintype.card (Fin (Fintype.card (fin_g_coproduct g)) → Fin (Fintype.card (fin_g_coproduct g) + 1))))
  convert scalar_mul_quotient_rule (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [map_commutes_with_nsmul, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩

end almost_complex_lattice_automorphic.integer_matrix_properties.intertwining_algebraic_properties
