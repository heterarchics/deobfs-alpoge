import Proofs.computable_lattice_solution
import Proofs.ramification_finiteness_2
import Proofs.computable_ring_existence

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Module NumberField IntermediateField galois_stabilizer_spec galois_stabilizer_arithmetic.padic_norm_roots_of_unity number_field_discriminant_height_bounds.prime_ideal_containment_set
open private valid_polarization_structure.lattice_property_transfer is_polarizable_by.lattice_property_transfer lattice_approximation_property_matrix_quadratic_forms.lattice_implies_extended_property from Proofs.lattice_property_transfer

def computable_search_for_number_field_elements : Prop := ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure →
  ∃ R : ℕ × (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ → List constraint_data_type, Computable R ∧ ∀ (E b : ℕ) (α : algebraic_closure_Q_galois_stabilizer_arithmetic) [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯),
    (∀ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, cover_structure b (δ : ℚ⟮α⟯) A ∧ cone_lift_structure x A) ∧
      ∀ M C, height_bound_family M C → (∀ g, bounding_constant_definition g ∣ M g) → auxiliary_bound_function_matrix_quadratic_forms M C b ≤ E → finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
        ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, cover_structure b (δ : ℚ⟮α⟯) A → ∃ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), cone_lift_structure x A

theorem matrix_witness_existence {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) :
    ∃ t, bounded_integral_multiples j E t := by
  obtain ⟨s, hs⟩ : (integer_centralizer_subring j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (twisted_trace_form E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (twisted_trace_form E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem bounded_degree_ring_existence {K : field_structure_def} [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : has_splitting_condition A := fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (ramification_finiteness_proved K A).1
  obtain ⟨Ω, fac, -⟩ := matrix_lattice_dichotomy (finrank ℚ K + dim A) (n + finrank ℚ K + (discr K).natAbs) K A _ _ _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.schematization_data_2
  obtain ⟨j, affine_transform, pr⟩ := polarized_implies_complex_structure_exists fac.1
  obtain ⟨t, span⟩ := matrix_witness_existence j (-J _ ℤ)
  replace span := span.mono (le_self_add (b := Fintype.card (Fin (8 * dim A) ⊕ Fin (8 * dim A))))
  obtain ⟨H, -, f⟩ := cross_file_main_result
  obtain ⟨I, -, i⟩ := main_result_matrix_quadratic_forms_3 group_action_matrix_factorial_bound
  obtain ⟨χ, hχ⟩ := (motive_character_torsion_finiteness_result K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ trace_pairing_representative F.complex d := ⟨_, Nat.factorial_pos _,
    is_polarizable_by.lattice_property_transfer fac F.period_complex F.kernel affine_transform (valid_polarization_structure.lattice_property_transfer pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, polarization_condition_matrix_quadratic_forms_2 F.complex E k := ⟨_, by positivity,
    lattice_approximation_property_matrix_quadratic_forms.lattice_implies_extended_property (fac.lattice_membership_via_factorization affine_transform (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.period_complex F.kernel⟩
  obtain ⟨E', h_k_exists_2, inv⟩ := i _ _ F.complex F.law χ E (d + k + Fintype.card (frobenius_energy_measure (dim A))) le_add_self
    (dual.val_aeval_dvd (Nat.dvd_factorial d₀ (by omega))) (hE.val_aeval_dvd (Nat.dvd_factorial k₀ (by omega)))
    (unconditional_trivial_conclusion K A e _ F χ hχ E _ hE) fun s a ha => (motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 K A A e _ F F a ha).1 s
  exact ⟨_, F.finite_ball_covering hχ h_k_exists_2 (Nat.factorial_ne_zero _) inv⟩

theorem computable_matrix_existence.bounded_degree_factorization_existence {β : ℕ → ℕ} (hβ : ∀ n, β n ≤ n) (s : computable_matrix_existence β) :
    ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : field_structure_def) [NumberField K] n N (A : proper_integral_group_object_galois_stabilizer_arithmetic K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      bounded_rank_property (β N) n A → ∃ k m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms (dim A) k m,
        9 ∣ k ∧ c.good_hypotheses K n ∧ c.choice_admissibility (H (n, N)) ∧ c.chamber_condition A := by
  obtain ⟨k, hk, base_case_implies_step, covers⟩ := (frames_implies motive_character_torsion_finiteness_result (subadditive_log_growth hβ motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 unconditional_trivial_conclusion
    (subadditive_implies_growth_bound hβ s) (main_result_matrix_quadratic_forms_3 group_action_matrix_factorial_bound))).bounded_by_exists_sup 6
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
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (base_case_implies_step N)), p, q, u⟩

theorem computable_finite_sum_matrix_quadratic_forms_2 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (computable_nat_list_sum (map (computable_list_range_computable_function_closure_5 hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computable_matrix_quadratic_forms_2 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (auxiliary_bound_function_matrix_quadratic_forms M C) := by
  have p : Computable bounding_function_n := by
    unfold bounding_function_n
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable discriminant_bound_number_field.power_tower_base := by
    unfold discriminant_bound_number_field.power_tower_base
    fun_prop
  have D := d.comp (add p (computable_finite_sum_matrix_quadratic_forms_2 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 := pow (hM.comp .snd) .snd
  exact add D (computable_finite_sum_matrix_quadratic_forms_2 n (add (mul (mul q q) (mul q q))
    (computable_finite_sum_matrix_quadratic_forms_2 (add (D.comp .fst) (.const 1)) (hC.comp (snd .fst) .snd).to₂)).to₂)

theorem main_result_56 : computable_search_for_number_field_elements := by
  intro _ field
  obtain ⟨β, hβ, s, cubic_growth_dominance⟩ := equiv_family_existence
  obtain ⟨H, hH, complete⟩ := s.bounded_degree_factorization_existence hβ
  obtain ⟨R, hR, search⟩ := primcodable_implies (fun f => computability_structure_from_field f) field
  obtain ⟨N, hN, level⟩ := bracketing_existence_bound field
  have π : Computable fun x : (ℕ × (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ => x.1.2 := snd .fst
  refine ⟨_, computable_fin_encoding.computable_flat_map_of_computable_list (computable_list_range_computable_function_closure_5 (add (snd .snd) (.const 1))) (hR.comp (((computable_fst_computable_function_closure_5 π).pair (hN.comp π)).pair
    (Computable.snd.pair (hH.comp ((hN.comp π).pair (add (hN.comp π) (computable_fst_computable_function_closure_5 .fst))))))), fun E b α _ x => ?_⟩
  obtain ⟨h₂, h₃, field_sum_sq_bound, sigma_tendsto_at_top⟩ := level α (x : ℚ⟮α⟯) b
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) = 2 * ((x : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) = 3 * ((x : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) := rfl
  refine ⟨fun y hy => ?_, fun M C θ d p deg o A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, nine, valid, test, test', trivial_cone_ring_equiv_extension⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_dim_3, -⟩ := valid.existence_of_dim_g_field_with_property
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), (integral_element_norm_two_three x).2
      ⟨(valid.ring_membership_equiv h_dim_3 x).1 test,
        (valid.three_x_torsion_criterion nine (fun B _ _ => bounded_degree_ring_existence B) h_dim_3 x).1 test'⟩⟩, trivial_cone_ring_equiv_extension A h_dim_3⟩
  · have hb := cubic_growth_dominance M C θ d b _ (le_add_right h₃) (le_add_left p)
    obtain ⟨p, q⟩ := (integral_element_norm_two_three x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, h_dim_3⟩ := complete _ _ _ A h₂ le_self_add
      (le_min (deg.trans hb) (deg.trans h₃)) field_sum_sq_bound ⟨good.1.trans hb, fun w E l => p w E
        (le_antisymm (norm_embedding_le_one (E.e.comp (algebraMap ℚ⟮α⟯ algebraic_closure_Q_galois_stabilizer_arithmetic)) (2 * x)) (two ▸ sigma_tendsto_at_top _ E.e (by simpa using o) l))⟩
    have test := (valid.ring_membership_equiv h_dim_3 x).2 p
    have test' := (valid.three_x_torsion_criterion nine (fun B _ _ => bounded_degree_ring_existence B) h_dim_3 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, trivial_cone_ring_equiv_extension⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, trivial_cone_ring_equiv_extension A h_dim_3⟩

end matrix_quadratic_forms_2
