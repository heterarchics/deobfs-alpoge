import Proofs.valuation_submodule_idempotent

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.equivariant_pair_congruence
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.W Matrix Module almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.Lie (Sub commutator_x)

variable {n c₀ : ℕ} {L : structure_alt_jac n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {O : ValuationSubring K} {β c y : K} {U : theta_function_properties_trace_identities_and_valuation_bounds n K}
def idempotent_projection_transfer (d : Loc L ι c₀ O β U) : Prop := ∀ c (h : c ≠ 0) (E : Matrix ι ι K), entries_in_ring O E → E * E = E → ∀ g : ι → d.Γ,
  (∀ γ : d.Γ, ∃ j, (1 - E) * ((g j)⁻¹ * γ).1.2.1 * E ∈ submatrix_2 O h ∧ (1 - E) * (γ⁻¹ * g j).1.2.1 * E ∈ submatrix_2 O h) →
    ∀ x ∈ U, entries_in_ring O (d.ρ x) → (1 - E) * β • d.ρ x * E ∈ submatrix_2 O h
theorem idempotent_projection_transfer.up {d : Loc L ι c₀ O β U} (s : idempotent_projection_transfer d) (m : c ∈ O) : idempotent_projection_transfer (up d m) := fun t h E i e g a x p q => by
  rw [mul_smul, mul_smul_comm, smul_mul_assoc]
  exact Submodule.smul_mem _ (⟨c, m⟩ : O) (s t h E i e g a x p q)
section
variable (O U) (V : theta_function_properties_trace_identities_and_valuation_bounds n K) (ρ : vec_2 n K →ₗ[K] Matrix ι ι K)
def height_growth_structure (g : sq_matrix n K) (h : Matrix ι ι K) : Prop := entries_in_ring O g ∧ entries_in_ring O h ∧ ∀ x ∈ U, g *ᵥ x ∈ U ∧ (x ∈ V → g *ᵥ x ∈ V) ∧
  h * ρ x = ρ (g *ᵥ x) * h
def seminorm_structure (h h' : Matrix ι ι K) : Prop := h * h' = 1 ∧ ∃ g g', g * g' = 1 ∧ height_growth_structure O U V ρ g h ∧ height_growth_structure O U V ρ g' h'
def AuxiliaryDataStructure (c : K) (A : Matrix ι ι K) : Prop := ∀ i j, O.valuation (A i j) < O.valuation c
def idempotent_congruence_condition (β : K) : Prop := ∀ c ≠ 0, ∀ E : Matrix ι ι K, entries_in_ring O E → E * E = E → ∀ s s' : ι → Matrix ι ι K,
  (∀ j, seminorm_structure O U V ρ (s j) (s' j)) → (∀ h h', seminorm_structure O U V ρ h h' → ∃ j, AuxiliaryDataStructure O c ((1 - E) * (s' j * h) * E) ∧
    AuxiliaryDataStructure O c ((1 - E) * (h' * s j) * E)) → ∀ x ∈ U, entries_in_ring O (ρ x) → AuxiliaryDataStructure O c ((1 - E) * β • ρ x * E)
variable {O U V ρ}
theorem height_growth_structure.mul {g g' h h'} (p : height_growth_structure O U V ρ g h) (q : height_growth_structure O U V ρ g' h') : height_growth_structure O U V ρ (g * g') (h * h') :=
  ⟨O.toSubring.matrix.mul_mem p.1 q.1, O.toSubring.matrix.mul_mem p.2.1 q.2.1, fun x m => by
    obtain ⟨a, b, e⟩ := q.2.2 x m
    obtain ⟨a', b', e'⟩ := p.2.2 _ a
    rw [← mulVec_mulVec]
    exact ⟨a', b' ∘ b, by rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩⟩
theorem height_growth_structure.one_2 : height_growth_structure O U V ρ 1 1 := ⟨one_mem O.toSubring.matrix, one_mem O.toSubring.matrix, fun x m => by simp [m]⟩
end
def max_bound_bounded_arithmetic_instances_3_2 (d : Loc L ι c₀ O β U) : Loc L ι c₀ O β U :=
  { d with
    Γ := { carrier := {γ | height_growth_structure O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.1 γ.2.1 ∧ height_growth_structure O U (d.𝔰 ⊔ d.𝔢) d.ρ γ⁻¹.1.1 γ⁻¹.2.1}
           mul_mem' := fun p q => ⟨p.1.mul q.1, q.2.mul p.2⟩
           one_mem' := ⟨height_growth_structure.one_2, height_growth_structure.one_2⟩
           inv_mem' := fun p => ⟨p.2, p.1⟩ }
    grp := fun _ h => h.1 }
theorem restricted_group_preserves_property {d : Loc L ι c₀ O β U} (s : d.bounded_rational_submodule) : (max_bound_bounded_arithmetic_instances_3_2 d).bounded_rational_submodule := fun Γ _ a b ⟨π, pi_ne_zero_3, e⟩ x p q =>
  have l : d.Γ ≤ (max_bound_bounded_arithmetic_instances_3_2 d).Γ := fun γ m => ⟨d.grp γ m, d.grp _ (inv_mem m)⟩
  Submodule.span_mono (Set.image_mono inf_le_left) (s (Γ ⊓ d.Γ) inf_le_right
    ((Subgroup.inf_relIndex_right _ _).trans_ne fun z => a (Subgroup.relIndex_eq_zero_of_le_right l z))
    ((Subgroup.inf_relIndex_right _ _).trans_le ((Subgroup.relIndex_le_of_le_right l a).trans b))
    ⟨π, pi_ne_zero_3, fun γ m u => ⟨e γ (l m) u, m⟩⟩ x p q)
theorem eval_one_iff_mem_span (d : Loc L ι c₀ O β U) : idempotent_projection_transfer (max_bound_bounded_arithmetic_instances_3_2 d) ↔ idempotent_congruence_condition O U (d.𝔰 ⊔ d.𝔢) d.ρ β := by
  have k : ∀ γ : (max_bound_bounded_arithmetic_instances_3_2 d).Γ, seminorm_structure O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.2.1 γ⁻¹.1.2.1 := fun γ => ⟨γ.1.2.mul_inv, _, _, γ.1.1.mul_inv, γ.2⟩
  have k' : ∀ h h', seminorm_structure O U (d.𝔰 ⊔ d.𝔢) d.ρ h h' → ∃ γ : (max_bound_bounded_arithmetic_instances_3_2 d).Γ, γ.1.2.1 = h ∧ γ⁻¹.1.2.1 = h' := fun h h' ⟨e, g, g', e', p⟩ =>
    ⟨⟨(⟨g, g', e', mul_eq_one_comm.1 e'⟩, ⟨h, h', e, mul_eq_one_comm.1 e⟩), p⟩, rfl, rfl⟩
  refine ⟨fun s c h E i e u u' p a => ?_, fun s c h E i e g a => s c h E i e _ _ (fun j => k (g j)) fun u u' p => ?_⟩
  · choose g g1 g2 using fun j => k' _ _ (p j)
    obtain rfl := funext g1
    obtain rfl := funext g2
    exact s c h E i e g fun γ => a _ _ (k γ)
  · obtain ⟨γ, rfl, rfl⟩ := k' _ _ p
    exact a γ
def proj_second_component (A : sq_matrix n K) : theta_function_properties_trace_identities_and_valuation_bounds n K := LinearMap.ker A.mulVecLin
theorem kernel_map_surjective : Function.Surjective (proj_second_component : sq_matrix n K → _) := fun V => by
  obtain ⟨f, h⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := V))
  refine ⟨LinearMap.toMatrix' (LinearMap.id - V.subtype ∘ₗ f), Submodule.ext fun x => ?_⟩
  rw [proj_second_component, LinearMap.mem_ker, mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  exact sub_eq_zero.trans ⟨fun e => Set.mem_of_eq_of_mem e (f x).2, fun m => (congrArg Subtype.val (LinearMap.congr_fun h ⟨x, m⟩)).symm⟩
variable (L c₀ O β y U) in
def compatible_subring_structure (Z 𝔢 𝔰 𝔱 : theta_function_properties_trace_identities_and_valuation_bounds n K) (e : Fin n → sq_matrix n K) (ρ : vec_2 n K →ₗ[K] Matrix ι ι K) (f : Fin n → vec_2 n K) : Prop :=
  (is_killing_subalgebra L 𝔢 ∧ is_killing_subalgebra L U ∧ is_killing_subalgebra L 𝔰 ∧ ∀ x ∈ 𝔰, x ∈ 𝔢 ⊔ U) ∧ ((∀ a ∈ Z, commutes_with_all_tovs L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, commutes_with_all_tovs L a U) ∧
  ((∀ i, f i ∈ Z ∧ ∀ χ, ∃ m : Finset.Icc (-c₀ : ℤ) c₀, ad L K (f i) * e χ = (m.1 : K) • e χ) ∧
    ∀ x ∈ Z, ∃ a : Fin n → K, ∑ i, a i • f i = x) ∧ (∀ a, commutes_with_all_tovs L a (Z ⊔ 𝔢 ⊔ 𝔰) → commutes_with_all_tovs L a U) ∧
  (((∀ χ, e χ * e χ = e χ) ∧ (∀ χ ψ, χ ≠ ψ → e χ * e ψ = 0) ∧ ∑ χ, e χ = 1) ∧ (∀ χ, entries_in_ring O (β • e χ)) ∧ (∀ x ∈ 𝔱, x ∈ 𝔰) ∧
    (∀ x ∈ 𝔰, commutes_with_all_tovs L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ∃ a : Fin n → K, ∑ i, a i • e i = ad L K s) ∧ (β ∈ O ∧ good_action_structure L O β 𝔢) ∧
  ((∀ x ∈ U, ∀ z ∈ U, ρ x = ρ z → x = z) ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (commutator_x L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧
    (monotone_predicate_le O x → entries_in_ring O (β • ρ x)) ∧ ((∀ a ∈ U, entries_in_ring O (ρ a) → (ρ x * ρ a).trace ∈ O) → entries_in_ring O (β • ρ x))) ∧
  idempotent_congruence_condition O U (𝔰 ⊔ 𝔢) ρ β ∧ ∃ x ∈ U, (∀ a ∈ U, monotone_predicate_le O a → x ⬝ᵥ transpose_relation L K *ᵥ a ∈ O) ∧ ∃ i, y = x i
variable (L ι c₀ O) in
def pairing_with_nu_definition (p : K × K) : Prop := ∃ (u z e s t : sq_matrix n K) (ε : Fin n → sq_matrix n K) (r : Fin n → Matrix ι ι K) (f : Fin n → vec_2 n K),
  compatible_subring_structure c₀ L O p.1 p.2 (proj_second_component u) (proj_second_component z) (proj_second_component e) (proj_second_component s) (proj_second_component t) ε (Fintype.linearCombination K r) f
variable (L ι c₀ O) in
def epsilon_lift (p : K × K) : Prop := ∃ (U : theta_function_properties_trace_identities_and_valuation_bounds n K) (d : Loc L ι c₀ O p.1 U), idempotent_projection_transfer (max_bound_bounded_arithmetic_instances_3_2 d) ∧
  ∃ x ∈ U, (∀ a ∈ U, monotone_predicate_le O a → x ⬝ᵥ transpose_relation L K *ᵥ a ∈ O) ∧ ∃ i, p.2 = x i
open Polynomial in
theorem volume_bound_measure {A E : sq_matrix n K} {t : K} (h : A * E = t • E) (p : ℤ[X]) : aeval A p * E = aeval t p • E := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, ← Algebra.smul_def, algebraMap_smul]
  | add p q a b => rw [map_add, map_add, add_mul, add_smul, a, b]
  | monomial k a b => rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X, mul_assoc, h, mul_smul_comm, b,
      smul_smul, mul_comm]
theorem pair_conditions_equivalent [CharZero K] {p : K × K} : pairing_with_nu_definition c₀ L ι O p ↔ epsilon_lift c₀ L ι O p := by
  have pr : ∀ t : K, Polynomial.aeval t (∏ i ∈ Finset.Icc (-c₀ : ℤ) c₀, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0 ↔
      ∃ m : Finset.Icc (-c₀ : ℤ) c₀, t = m.1 := fun t => by simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨u, z, e, s, t, ε, r, f, a1, a2, ⟨a3, h_iterate_bound_17⟩, a_le_t_minus_invR_times_J_with_Q, ⟨ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r⟩, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩
    refine ⟨_, ⟨proj_second_component z, proj_second_component e, proj_second_component s, ε, _, ⊥, ⟨⟨h_implies_conclusion a1.1, h_implies_conclusion a1.2.1, h_implies_conclusion a1.2.2.1, a1.2.2.2⟩, a2, fun x m => ?_, a_le_t_minus_invR_times_J_with_Q⟩,
      ⟨⟨⟨ackermann_bound_by_A.1, ackermann_bound_by_A.2.1⟩, ackermann_bound_by_A.2.2⟩, iterate_ack_four_le_ack_six, _, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, fun x m => (Submodule.mem_span_range_iff_exists_fun K).2 (a_9_le_g_r x m)⟩, bound_iterated, k_leq_R_bound,
      fun γ m => Subgroup.mem_bot.1 m ▸ height_growth_structure.one_2⟩, (eval_one_iff_mem_span _).2 card_le_two_pow_T, block_matrix_assembly⟩
    obtain ⟨a, rfl⟩ := h_iterate_bound_17 x m
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a3 i).1, (mul_one _).symm.trans ?_⟩)
    rw [← ackermann_bound_by_A.2.2, Finset.mul_sum]
    exact Finset.sum_eq_zero fun χ _ => ((a3 i).2 χ).elim fun m h => by rw [volume_bound_measure h, (pr _).2 ⟨m, rfl⟩, zero_smul]
  · rintro ⟨U, d, card_le_two_pow_T, block_matrix_assembly⟩
    rw [eval_one_iff_mem_span] at card_le_two_pow_T
    obtain ⟨Z, E, S, ε, ρ, Γ, ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩, ⟨ackermann_bound_by_A, iterate_ack_four_le_ack_six, T, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r⟩, bound_iterated, k_leq_R_bound, index_three⟩ := d
    obtain ⟨f, f1, f2⟩ := span_has_finite_basis (S := {z ∈ Z | bounded_representation_data c₀ (ad L K z)}) ⟨zero_mem _, by
      rw [bounded_representation_data, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [ad_zero_simultaneous_diagonalization_lie]⟩
    obtain ⟨r, rfl⟩ : ∃ r, Fintype.linearCombination K r = ρ := ⟨fun i => ρ (Pi.single i 1), LinearMap.ext fun x => by
      simp only [Fintype.linearCombination_apply, ← map_smul, ← map_sum, ← pi_eq_sum_univ']⟩
    obtain ⟨u, rfl⟩ := kernel_map_surjective U
    obtain ⟨z, rfl⟩ := kernel_map_surjective Z
    obtain ⟨e, rfl⟩ := kernel_map_surjective E
    obtain ⟨s, rfl⟩ := kernel_map_surjective S
    obtain ⟨t, rfl⟩ := kernel_map_surjective T
    have span_range_fun := fun x m => (Submodule.mem_span_range_iff_exists_fun K).1 (a_9_le_g_r x m)
    refine ⟨u, z, e, s, t, ε, r, f, ⟨implies_killing a1.1, implies_killing a1.2.1, implies_killing a1.2.2.1, a1.2.2.2⟩, a2, ⟨fun i => ⟨(f1 i).1, fun χ => ?_⟩,
      fun x m => f2 x (a3 m)⟩, a_le_t_minus_invR_times_J_with_Q, ⟨⟨ackermann_bound_by_A.idem, ackermann_bound_by_A.ortho, ackermann_bound_by_A.complete⟩, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, span_range_fun⟩, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩
    obtain ⟨a, h⟩ := span_range_fun _ (Submodule.mem_sup_right (f1 i).1)
    have k : ad L K (f i) * ε χ = a χ • ε χ := by
      rw [← h, Finset.sum_mul, Finset.sum_eq_single χ (fun ψ _ o => by rw [smul_mul_assoc, ackermann_bound_by_A.ortho o, smul_zero]) (by simp),
        smul_mul_assoc, (ackermann_bound_by_A.idem χ).eq]
    obtain o | o := smul_eq_zero.1 ((volume_bound_measure k _).symm.trans ((congrArg (· * ε χ) (f1 i).2).trans (zero_mul _)))
    · obtain ⟨m, o⟩ := (pr _).1 o
      exact ⟨m, by rw [k, o]⟩
    · exact ⟨⟨0, by simp⟩, by rw [o, mul_zero, smul_zero]⟩
theorem epsilon_lift.lift_mul_invariance {u u' : K} (a : u ∈ O) (b : u' ∈ O) : epsilon_lift c₀ L ι O (β, y) → epsilon_lift c₀ L ι O (u * β, u' * y) :=
  fun ⟨U, d, s, x, m, h, i, e⟩ => ⟨U, up d a, s.up a, u' • x, U.smul_mem _ m, fun z p q => smul_dotProduct u' x _ ▸ mul_mem b (h z p q),
    i, congrArg (u' * ·) e⟩

end fast_growing_bounds_algebraic.equivariant_pair_congruence
