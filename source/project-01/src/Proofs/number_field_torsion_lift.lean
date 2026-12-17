import Proofs.bounded_height_complex
import Proofs.galois_span_decomposition
import Proofs.matrix_integral_factorization
import Proofs.field_height_product
import Proofs.computable_height_bound_6
import Proofs.height_integer_relations
import Proofs.height_embedding_bounds

namespace matrix_quadratic_forms_2

open discriminant_bound_number_field galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure NumberField Height

theorem number_field_embedding_conjugate_element {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ} (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, bounded_height_and_action_data (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := number_field_discriminant_height_bounds.nat_computable_arithmetic.dependent_pair_implies_algebraic_element hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl, (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((bounded_height_framework_2.well_behaved_after_move.height_le_log_of_embeddings_bound int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_, fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem lift_ring_aut_to_number_field (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (σ : RingAut ℂ) : ∃ γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.normal ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal algebraic_closure_Q_galois_stabilizer_arithmetic).toRingEquiv, τ.restrictNormal_commutes algebraic_closure_Q_galois_stabilizer_arithmetic⟩

variable {K : field_structure_def} {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k N M : ℕ}

theorem abelian_variety_multiplicative_structure.torsion_element_lift (F : abelian_variety_multiplicative_structure A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : galois_stabilizer_spec.main_structure_unitary_approximation_setup A, N • P = 0 ∧ galois_stabilizer_spec.valuation_ring_structure.map A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.schematization_data_2.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_, (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.frobenius_action 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : frobenius_energy_measure g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem abelian_variety_multiplicative_structure.number_field_extension_with_bounded_discriminant [NumberField K] (F : abelian_variety_multiplicative_structure A e g) {X : abelian_variety_data g k _ _}
    (c : F.covering_structure X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : galois_stabilizer_spec.rule_entry K) (E : galois_stabilizer_spec.padic_data w), n < E.p → galois_stabilizer_spec.ramification_condition_ramification_uniformization A w) :
    ∃ (L : field_structure_def) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (discriminant_log_bound_coefficient D * (n * n.factorial + n + 1)) ∧ ∀ σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight (embed_real_vector A) N₀
  obtain ⟨L, _, -, deg, fix⟩ := torsion_extension_criterion (DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup (embed_real_vector A))) fin
    ((vanishing_ideal_cone_geometry.summand_weight _ (embed_real_vector A) _ N₀).2.le.trans (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := finite_split_primes_bound K n
  refine ⟨L, ‹_›, deg, log_bound_on_integer hK size (discriminant_log_upper_bound deg S fun w hw hf γ i => (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.torsion_element_lift N₀ hy
  obtain ⟨γ, hγ⟩ := lift_ring_aut_to_number_field e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : galois_stabilizer_spec.stabilizer_of_intermediate_field K) • P = P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine galois_stabilizer_spec.valuation_ring_structure.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (galois_stabilizer_spec.spec_map_of_ring_hom_abelian_variety_classification e) P.additive_spec_hom_left_component) =
    CategoryTheory.CategoryStruct.comp (galois_stabilizer_spec.spec_map_of_ring_hom_abelian_variety_classification e)
      (CategoryTheory.CategoryStruct.comp (galois_stabilizer_spec.spec_map_of_ring_hom_abelian_variety_classification (γ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic)) P.additive_spec_hom_left_component)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem abelian_variety_data.torsion_annihilated_element_structure {C : Type} [AddCommGroup C] {Γ} (X : abelian_variety_data g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.sigma_eval_def b x = 0 ∨ ∃ (n : ℤ) (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M), X.sigma_eval_def b x = ex (1 / M ^ 2) ^ n * evaluate_quadratic_form M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = main_result_degree_four M l := by
    rw [main_result_degree_four, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold abelian_variety_data.sigma_eval_def
  split_ifs
  · exact .inr (theta_shift_identity_matrix_quadratic_forms_2 X.symm_implies _ b ▸ gaussian_sum_decomposition_matrix_quadratic_forms_3 X.symm_implies M₀ d l b)
  · exact .inl rfl

theorem abelian_variety_data.height_bound_via_number_field {C : Type} [AddCommGroup C] {Γ} (X : abelian_variety_data g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : theta_data_structure g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (evaluate_quadratic_form M X.Ω b₀)⁻¹ * X.sigma_eval_def a x = z.i y ∧ logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  rw [eq] at hκ
  rcases X.torsion_annihilated_element_structure M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← ex_mul_pow,
      approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) 1 (by push_cast; field_simp; ring), approximation_hypotheses_valuation_definitions.ex_zero])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ infinite_place_coefficient_data, mul_left_comm, inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (quotient_mul_height_bound _ _ _)

theorem abelian_variety_data.torsion_element_is_algebraic {C : Type} [AddCommGroup C] {Γ} (X : abelian_variety_data g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {c ε θ} (ex_mem_degree_sum : noetherian_condition e X.Ω c ε θ) {b₀} (n₀ : evaluate_quadratic_form M X.Ω b₀ ≠ 0) (a) {m : ℕ} (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((evaluate_quadratic_form M X.Ω b₀)⁻¹ • X.sigma_eval_def a) x) := by
  have alg (y : algebraic_closure_Q_galois_stabilizer_arithmetic) : IsAlgebraic ℚ (e y) := ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have coefficient_true_branch (j : ℕ) (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) j) : evaluate_quadratic_form j X.Ω r = c * e (θ (project_to_tail r)) :=
    .trans (congrArg (relation_data_fast_growing_bounds_algebraic X.Ω) (by ext <;> simp [scaled_y0, replace_form, project_to_tail])) (ex_mem_degree_sum.coefficient_true_branch (project_to_tail r))
  have root (j : ℕ) : ex (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) := ((ex_mem_degree_sum.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.torsion_annihilated_element_structure (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [coefficient_true_branch] at n₀
  rw [v, coefficient_true_branch M, coefficient_true_branch (M * m), root, mul_left_comm, inv_mul_eq_div, mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

theorem computable_growth_implies_growth {β : ℕ → ℕ} (hβ : Computable β) (h : computable_two_arg_lattice_bound β) : computable_bounded_realization β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := computable_height_bound_matrix_quadratic_forms_3
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * β n)).factorial * β n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (discriminant_log_bound_coefficient D * (n * n.factorial + n + 1)) + (power_tower_base (β n + t) + 3 ^
        (discriminant_log_bound_coefficient (power_tower_base (β n + t)) * (n * n.factorial + n + 1))) + (H n t + (β n + β n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * β x.1)).factorial * β x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable power_tower_base := by
      unfold power_tower_base
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (discriminant_log_bound_coefficient x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := discriminant_log_bound_coefficient_is_computable
      generalize discriminant_log_bound_coefficient = τ at this ⊢
      fun_prop
    exact ⟨_, prime_ideal_containment_set.add (prime_ideal_containment_set.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (prime_ideal_containment_set.add (hβ.comp .fst) .snd)))))
      (prime_ideal_containment_set.add hH (by fun_prop : Computable fun x : ℕ × ℕ => β x.1 + β x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb hg hK good k M X M₀ sq_matrix d c => ?_⟩
  obtain ⟨D, hD, b⟩ := b n t
  beta_reduce
  generalize B (n, t) = B at b ⊢
  obtain ⟨L', _, truncation_totalDegree_bound, h_trunc, fix⟩ := F.number_field_extension_with_bounded_discriminant c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans sq_matrix
  have z_sub_x_ne_zero : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have algebraic_element_periodic_under_ring_endo (m : frobenius_energy_measure (galois_stabilizer_spec.dim A) → ℤ) :
      affine_transform X.Ω (lattice_span (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, ring_automorphism_lifting.K.affine_transform]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : frobenius_energy_measure (galois_stabilizer_spec.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (algebraic_element_periodic_under_ring_endo (Sum.elim l.1 l.2))⟩
  have exp (m : frobenius_energy_measure (galois_stabilizer_spec.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← algebraic_element_periodic_under_ring_endo, ← map, ← map_nsmul, X.exponent]
  have low := h n t K A _ _ _ _ hb hg hK good F.schematization_data_2 X.Ω ⟨X.symm_implies, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := finite_split_primes_bound K n
  obtain ⟨e', ε, _, _, Y, ρ, sc_iterate_predicate, eq', -, r⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (g := galois_stabilizer_spec.dim A) (u := F.exp) rfl
    ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩ X.symm_implies hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, field_sum_sq_bound⟩ := number_field_extension_with_discriminant_bound (n := β n + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left sq_matrix) z_sub_x_ne_zero (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (sc_iterate_predicate.unit_is_type_fn X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => sc_iterate_predicate.torus_section X.ne_zero r
  replace field_sum_sq_bound := log_bound_on_integer hK size field_sum_sq_bound
  replace eq := eq.trans eq'
  have ex_mem_degree_sum := eq' ▸ Y.ex_mem_degree_sum
  generalize 3 ^ (discriminant_log_bound_coefficient D * _) = x₁, 3 ^ (discriminant_log_bound_coefficient _ * _) = x₂, power_tower_base _ = x₃ at b deg field_sum_sq_bound h_trunc
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.symm_implies (eq ▸ low.mono (by omega)) (matrix_integral_factorization_condition_holds _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := number_field_embedding_conjugate_element z.i hL (field_sum_sq_bound.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := number_field_embedding_conjugate_element (B := B) (e.comp (algebraMap L' algebraic_closure_Q_galois_stabilizer_arithmetic)) (truncation_totalDegree_bound.trans (by omega))
    (h_trunc.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := rational_linear_combination_fixed_field o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (nonvanishing_specialization_matrix_quadratic_forms X.symm_implies (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) M₀)
  have val := fun a x => X.height_bound_via_number_field M₀ d z eq b₀ a (x := x)
  refine ⟨(evaluate_quadratic_form M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((nat_self_bounded_height s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.torsion_element_is_algebraic M₀ d ex_mem_degree_sum n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end matrix_quadratic_forms_2
