import Proofs.computable_property_transfer

namespace matrix_quadratic_forms_2

variable {β : ℕ → ℕ}

section
open Matrix galois_stabilizer_spec
open private trace_pairing_representative.val_aeval_dvd polarization_condition_matrix_quadratic_forms_2.val_aeval_dvd valid_polarization_structure.lattice_property_transfer is_polarizable_by.lattice_property_transfer
  lattice_approximation_property_matrix_quadratic_forms.lattice_implies_extended_property from Proofs.lattice_property_transfer

theorem subadditive_implies_growth_bound (hβ : ∀ n, β n ≤ n) (s : computable_matrix_existence β) : computable_complex_factorial_bound β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := cross_file_main_result
  let t : ℕ → ℕ := fun n => S n + 16 * n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := number_field_discriminant_height_bounds.prime_ideal_containment_set.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_factorial_computable_function_closure_5 (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_factorial_computable_function_closure_5 hs)
      (number_field_discriminant_height_bounds.prime_ideal_containment_set.pow (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul hs hs) (.const 1)) hs)) (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, affine_transform, span⟩ := s n K A _ _ _ _ hb hd hK good F.schematization_data_2
  replace hd := hd.trans (hβ n)
  obtain ⟨j', algebraic_element_periodic_under_ring_endo, pr⟩ := polarized_implies_complex_structure_exists fac.1
  obtain rfl : j = j' := affine_transform.map_gl_mul_inv (affine_transform.1.trans algebraic_element_periodic_under_ring_endo.1.symm)
  have card : Fintype.card (Fin (8 * galois_stabilizer_spec.dim A) ⊕ Fin (8 * galois_stabilizer_spec.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : bounded_integral_multiples j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨trace_pairing_representative.val_aeval_dvd (is_polarizable_by.lattice_property_transfer fac F.period_complex F.kernel affine_transform (valid_polarization_structure.lattice_property_transfer pr card span))
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (lattice_approximation_property_matrix_quadratic_forms.lattice_implies_extended_property
      (fac.lattice_membership_via_factorization affine_transform (Nat.factorial_ne_zero _) (f _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.period_complex F.kernel).imp
      fun E h => polarization_condition_matrix_quadratic_forms_2.val_aeval_dvd h (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem subadditive_log_growth (hβ : ∀ n, β n ≤ n) (l : motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_2) (c : motive_character_law_compatibility)
    (b : computable_complex_factorial_bound β) (i : bounded_integral_motive_existence) : computable_characteristic_bound β := by
  obtain ⟨H, hH, b⟩ := b
  obtain ⟨I, hI, i⟩ := i
  refine ⟨fun n => I (H n + 2 * n), hI.comp (by fun_prop), fun n K _ A e g F hb hg hK good χ hχ => ?_⟩
  obtain ⟨hd, E, hE⟩ := b n K A e g F hb hg hK good
  replace hg := hg.trans (hβ n)
  have hdvd : (H n).factorial ∣ (H n + 2 * n).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact i _ _ F.complex F.law χ E _ (by simp; omega) (trace_pairing_representative.val_aeval_dvd hd hdvd) (polarization_condition_matrix_quadratic_forms_2.val_aeval_dvd hE hdvd)
    (c K A e g F χ hχ E _ hE) fun s a ha => (l K A A e g F F a ha).1 s

end

section
open Matrix NumberField Module discriminant_bound_number_field galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure generic_point_structure

theorem subadditive_quasi_bound (hβ : ∀ n, β n ≤ n) (f : computable_lattice_bound_exists_matrix_quadratic_forms_3) (q : computable_degree_bound_for_number_field) (s : computable_matrix_existence β) :
    computable_two_arg_lattice_bound β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := iterated_bound_fn_is_computable
  have hH : Computable fun x : ℕ × ℕ => Q (iterated_bound_fn (x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * x.1 + (F (S x.1 + 16 * x.1 + x.2)).factorial)) := by
    generalize iterated_bound_fn = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (iterated_bound_fn (n + 8 + k.factorial) + S n + (9 * n + (F (S n + 16 * n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨sym_implies, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, affine_transform, span⟩ := s n K A σ U t u hb hA hK good x
  replace hb := hb.trans (hβ n)
  replace hA := hA.trans (hβ n)
  have inside := f _ _ (S n + 16 * n + k) _ W j Ω (by omega) factor affine_transform (span.mono (by omega))
    ⟨sym_implies, N, hN, ker, fun v ratio_le_sum_cross => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v ratio_le_sum_cross) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := finite_split_primes_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (g := galois_stabilizer_spec.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := number_field_extension_with_discriminant_bound (n := n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.unit_is_type_fn k₀ r)
    (by omega) k₀ le_add_self fun _ => B.torus_section k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open discriminant_bound_number_field galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure NumberField Height

attribute [local irreducible] Computable in
theorem subadditive_final_bound (hβ : ∀ n, β n ≤ n) (h : computable_two_arg_lattice_bound β) : computable_bounded_realization β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := computable_height_bound_matrix_quadratic_forms_3
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * n)).factorial * n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (discriminant_log_bound_coefficient D * (n * n.factorial + n + 1)) + (power_tower_base (n + t) + 3 ^
        (discriminant_log_bound_coefficient (power_tower_base (n + t)) * (n * n.factorial + n + 1))) + (H n t + (n + n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * x.1)).factorial * x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable power_tower_base := by
      unfold power_tower_base
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (discriminant_log_bound_coefficient x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := discriminant_log_bound_coefficient_is_computable
      generalize discriminant_log_bound_coefficient = τ at this ⊢
      fun_prop
    exact ⟨_, prime_ideal_containment_set.add (prime_ideal_containment_set.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (prime_ideal_containment_set.add .fst .snd)))))
      (prime_ideal_containment_set.add hH (by fun_prop : Computable fun x : ℕ × ℕ => x.1 + x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb' hg' hK good k M X M₀ sq_matrix d c => ?_⟩
  have hb := hb'.trans (hβ n)
  have hg := hg'.trans (hβ n)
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
  have low := h n t K A _ _ _ _ hb' hg' hK good F.schematization_data_2 X.Ω
   ⟨X.symm_implies, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := finite_split_primes_bound K n
  obtain ⟨e', ε, _, _, Y, ρ, sc_iterate_predicate, eq', -, r⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (g := galois_stabilizer_spec.dim A) (u := F.exp) rfl
    ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩ X.symm_implies hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, field_sum_sq_bound⟩ := number_field_extension_with_discriminant_bound (n := n + t) (le_add_right hb) (le_add_right hg) M₀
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

end

open ring_automorphism_lifting.K Module NumberField galois_stabilizer_spec

attribute [local irreducible] Computable in
theorem computable_matrix_existence.computable_height_bound_for_number_fields (hβ : ∀ n, β n ≤ n) (s : computable_matrix_existence β) : ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : field_structure_def) [NumberField K] n N (A : proper_integral_group_object_galois_stabilizer_arithmetic K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      bounded_rank_property (β N) n A → ∃ k m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms (dim A) k m, c.good_hypotheses K n ∧ c.choice_admissibility (H (n, N)) ∧ c.chamber_condition A := by
  obtain ⟨k, hk, covers⟩ := frames_implies motive_character_torsion_finiteness_result (subadditive_log_growth hβ motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 unconditional_trivial_conclusion
    (subadditive_implies_growth_bound hβ s) (main_result_matrix_quadratic_forms_3 group_action_matrix_factorial_bound))
  obtain ⟨B, hB, automorphism_invariant_existence⟩ := subadditive_final_bound hβ (subadditive_quasi_bound hβ computable_lattice_bound_exists_matrix_quadratic_forms_2 matrix_condition_transfer s)
  obtain ⟨r, hr, e₁⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ N, tower_exponent_bound_matrix_quadratic_forms N (16 * (k N).factorial) = r N :=
    ⟨_, by unfold tower_exponent_bound_matrix_quadratic_forms; fun_prop, fun _ => rfl⟩
  obtain ⟨l, hl, e₂⟩ : ∃ l : ℕ → ℕ, Computable l ∧ ∀ N, bound_b_k N (k N).factorial = l N :=
    ⟨_, by simp only [bound_b_k, e₁]; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, e₃⟩ : ∃ b : ℕ → ℕ, Computable b ∧ ∀ N, B N (l N) = b N := ⟨_, hB.comp .id hl, fun _ => rfl⟩
  obtain ⟨t, ht, e₄⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ N, height_bound_formula_matrix_quadratic_forms_4 (b N) (b N) = t N :=
    ⟨_, by unfold height_bound_formula_matrix_quadratic_forms_4; fun_prop, fun _ => rfl⟩
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ x : ℕ × ℕ, tower_function_8 x.2 x.1 (k x.2).factorial (b x.2) +
      x.1 * b x.2 * (2 * bound_b_k x.2 (k x.2).factorial ^ 2) + b x.2 = D x := by
    refine ⟨_, ?_, fun _ => rfl⟩
    simp only [tower_function_8, e₁, e₂, e₄]
    unfold height_bound_formula_matrix_quadratic_forms_4
    fun_prop
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun x => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + ((k x.2).factorial + D x + D x), by fun_prop,
    fun K _ n N A hn le hd field_sum_sq_bound ⟨d₂, good⟩ => ?_⟩
  obtain ⟨d₁, d₃⟩ := le_min_iff.1 hd
  have hK := And.intro (d₃.trans le) (field_sum_sq_bound.trans le)
  have h_good_bound := fun w E (o : N < padic_data.p E) => good w E (le.trans_lt o)
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((motive_character_torsion_finiteness_result K).2 A e).1
  obtain ⟨X, cover⟩ := covers N K A e _ F d₁ d₂ hK h_good_bound
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := automorphism_invariant_existence N (bound_b_k N (k N).factorial) K A e _ F d₁ d₂ hK h_good_bound _
    (bound_b_k (dim A) (k N).factorial) X (by unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (monotone_in_first_arg_matrix_quadratic_forms (by omega) (d₂.trans (hβ N)))))
    ((dvd_mul_right _ _).mul_right _) cover
  rw [e₂, e₃] at h low
  obtain ⟨m, C, p, q, u, -⟩ := matrix_quadratic_forms_2.computable_height_bound_for_number_fields motive_character_torsion_finiteness_result motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 holds_matrix_quadratic_forms_3 span_membership_from_condition_matrix_quadratic_forms_2 cover
    (d₂.trans (hβ N)) hn d₃ ((p_adic_invariance_discriminant_criterion_result K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
      (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans field_sum_sq_bound)) ⟨le_rfl, good⟩ c₀ h low (eq (n, N))
        (eq' (n, N))
  exact ⟨_, m, C, p, q, u⟩

end matrix_quadratic_forms_2
