module
public import Proofs.cone_transcendence
public import Proofs.jacobian_integrality_height
public import Proofs.integrality_dependence
public import Proofs.linear_system_degree_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.hermitian_matrix_identities

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype transcendence_cone_existence

section
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {X : L}

theorem discriminant_nonzero_integrality_dependence (M : auxiliary_polynomial_system_height_bound_transcendence s ρ w θ u v X n) :
    aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map X w)) M.Δ ≠ 0 := by
  intro h
  apply M.ne_zero.2.2.1
  have h' : aeval (triple_from_pair M.ℓ ρ θ u (cone_target_map X w)) (map (Int.castRingHom ℚ) M.Δ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact h
  have h0 := M.indep.eq_zero_of_aeval_eq_zero _ h'
  exact map_injective _ Int.cast_injective (by rw [h0, map_zero])

theorem base_evaluation_identity (M : auxiliary_polynomial_system_height_bound_transcendence s ρ w θ u v X n) : M.branch_scalar ∘ M.base = triple_from_pair M.ℓ ρ θ u (cone_target_map X w) := by
  funext j
  simp only [Function.comp_apply, auxiliary_polynomial_system_height_bound_transcendence.branch_scalar, M.poly_eval_vanish.1 j]
  exact mul_div_cancel_left₀ _ (discriminant_nonzero_integrality_dependence M)

theorem relation_vanishes_under_valuation (M : auxiliary_polynomial_system_height_bound_transcendence s ρ w θ u v X n) (i : ℕ) : aeval M.branch_scalar (M.rel i) = 0 := by
  have hmem : map (Int.castRingHom ℚ) (M.rel i) ∈ RingHom.ker (aeval (R := ℚ) M.branch_scalar) := by
    rw [show RingHom.ker (aeval (R := ℚ) M.branch_scalar) = _ from M.relations]
    exact Ideal.subset_span ⟨i, rfl⟩
  rw [RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap] at hmem
  exact hmem

theorem coordinates_are_integral (M : auxiliary_polynomial_system_height_bound_transcendence s ρ w θ u v X n) (k : Fin M.N) :
    IsIntegral (bounded_integral_presentation.adjoin_range_bounded_integral_presentation (M.branch_scalar ∘ M.base)) (M.branch_scalar k) := by
  rw [base_evaluation_identity]
  set t := triple_from_pair M.ℓ ρ θ u (cone_target_map X w)
  let φ : MvPolynomial (Fin (n + 2)) ℤ →+* bounded_integral_presentation.adjoin_range_bounded_integral_presentation t :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : bounded_integral_presentation.adjoin_range_bounded_integral_presentation t)).toRingHom
  refine ⟨(M.eqn k).map φ, (M.monic.2 k).map φ, ?_⟩
  have hφ : (algebraMap (bounded_integral_presentation.adjoin_range_bounded_integral_presentation t) L).comp φ = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · simp [φ]
  rw [Polynomial.eval₂_map, hφ]
  exact M.eval_in_ideal_2 k

end

theorem height_bound_monotone_integrality_dependence {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

abbrev witt_polynomial_data_index_type (N s n : ℕ) : Type :=
  Fin s ⊕ (Unit ⊕ {p : (B : Finset (Fin N)) × (B → Fin s) // p.1.card + (n + 2) = N})

def auxiliary_finset {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) : witt_polynomial_data_index_type N s n → MvPolynomial (Fin N) ℤ
  | .inl i => rel i
  | .inr (.inl _) => rename b Δ
  | .inr (.inr p) => det_update_col_def rel p.1.1 fun i => (p.1.2 i : ℕ)

def prepend_relation {σ : Type} (r : MvPolynomial σ ℤ) (rel : ℕ → MvPolynomial σ ℤ) : ℕ → MvPolynomial σ ℤ
  | 0 => r
  | i + 1 => rel i

theorem ideal_span_le_radical {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hrel : ∀ i, s ≤ i → rel i = 0) :
    Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪ {map (Int.castRingHom ℚ) (rename b Δ)} ∪
      {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (det_update_col_def rel B e)}) ≤
    bounded_integral_presentation.lifted_ideal ℚ (auxiliary_finset (s := s) rel b Δ) := by
  rw [Ideal.span_le]
  rintro p ((⟨i, rfl⟩ | rfl) | ⟨B, e, hB, rfl⟩)
  · by_cases hi : i < s
    · exact Ideal.subset_span ⟨.inl ⟨i, hi⟩, rfl⟩
    · show map _ (rel i) ∈ _
      rw [hrel i (not_lt.mp hi), map_zero]; exact zero_mem _
  · exact Ideal.subset_span ⟨.inr (.inl ()), rfl⟩
  · by_cases he : ∀ i, e i < s
    · exact Ideal.subset_span ⟨.inr (.inr ⟨⟨B, fun i => ⟨e i, he i⟩⟩, hB⟩), rfl⟩
    · push_neg at he
      obtain ⟨i, hi⟩ := he
      have h0 : det_update_col_def rel B e = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hrel _ hi]
      rw [h0, map_zero]; exact zero_mem _

theorem index_type_card_bound (N s n : ℕ) : card (witt_polynomial_data_index_type N s n) ≤ s + 1 + 2 ^ N * (s + 1) ^ N := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have h1 := Fintype.card_subtype_le (fun p : (B : Finset (Fin N)) × (B → Fin s) => p.1.card + (n + 2) = N)
  have h2 : card ((B : Finset (Fin N)) × (B → Fin s)) ≤ 2 ^ N * (s + 1) ^ N := by
    rw [Fintype.card_sigma]
    calc ∑ B : Finset (Fin N), card (B → Fin s) ≤ ∑ _B : Finset (Fin N), (s + 1) ^ N := by
          refine Finset.sum_le_sum fun B _ => ?_
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          calc s ^ B.card ≤ (s + 1) ^ B.card := Nat.pow_le_pow_left (Nat.le_succ s) _
            _ ≤ (s + 1) ^ N := Nat.pow_le_pow_right (Nat.succ_pos s) (by simpa using B.card_le_univ)
      _ = 2 ^ N * (s + 1) ^ N := by simp [Finset.card_univ, Fintype.card_finset]
  omega

theorem generator_height_bound {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hN : N ≤ s) (hrel : ∀ i, main_estimates_and_descent s (rel i)) (hΔ : main_estimates_and_descent s Δ)
    (j : witt_polynomial_data_index_type N s n) : main_estimates_and_descent (s * (3 * s)) (auxiliary_finset rel b Δ j) := by
  have hs : s ≤ s * (3 * s) := by rcases Nat.eq_zero_or_pos s with h | h <;> [simp [h]; nlinarith]
  rcases j with i | _ | ⟨⟨B, e⟩, hB⟩
  · exact height_bound_monotone_integrality_dependence hs (hrel i)
  · exact height_bound_monotone_integrality_dependence hs ((bounded_poly_closure_properties_holds (Fin (n + 2)) (Fin N) s s Δ 0).2.2.2.2.2.2.2.2.2.1 hΔ b)
  · have h_p_divides : ∀ i j : B, main_estimates_and_descent (2 * s) (pderiv (j : Fin N) (rel (e i : ℕ))) := fun i j =>
      (bounded_poly_closure_properties_holds (Fin N) (Fin N) s s (rel (e i : ℕ)) 0).2.2.2.2.2.2.2.2.1 (hrel _) j
    have det_bound_divisibility := (bounded_poly_closure_properties_holds (Fin N) B (2 * s) (2 * s) 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i : ℕ))) fun i j => h_p_divides i j
    have hB' : card B ≤ s := (Fintype.card_coe B ▸ B.card_le_univ.trans (by simpa using hN))
    refine height_bound_monotone_integrality_dependence ?_ det_bound_divisibility
    calc card B * (2 * s + card B) ≤ s * (2 * s + s) := Nat.mul_le_mul hB' (by omega)
      _ = s * (3 * s) := by ring

theorem support_size_decreases {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (s : ℕ) :
    s + s + 1 + (s + 1 + 2 ^ s * (s + 1) ^ s) ≤ G^[6] s ∧ s * (3 * s) ≤ G^[6] s := by
  have h0 : s ≤ G^[0] s := le_rfl
  have hs1 : s + 1 ≤ G^[1] s := hG.iterate_G_sum_bound 1 s
  have hs : s ≤ G^[1] s := hG.le_iterate_self 1 s
  have hp : (s + 1) ^ s ≤ G^[2] s := hG.two_pow_q_le_C hs1 hs
  have h2 : 2 ^ s ≤ G^[2] s := hG.up (hG.two_pow_le_next_iterate h0) (by norm_num)
  have hm : 2 ^ s * (s + 1) ^ s ≤ G^[3] s := hG.dual_scalar_mul_le h2 hp
  have h_unit_valuation_2 : s + 1 ≤ G^[3] s := hG.up hs1 (by norm_num)
  have ha : s + 1 + 2 ^ s * (s + 1) ^ s ≤ G^[4] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_unit_valuation_2 hm
  have hss : s + s + 1 ≤ s + 1 + 2 ^ s * (s + 1) ^ s := by
    have h3 := Nat.lt_two_pow_self (n := s)
    have h4 : 1 ≤ (s + 1) ^ s := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hss' : s + s ≤ G^[1] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h0 h0
  have h3s : s + s + s ≤ G^[2] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hss' hs
  refine ⟨hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hss.trans ha) ha) (by norm_num), hG.up ?_ (by norm_num : 3 ≤ 6)⟩
  calc s * (3 * s) = s * (s + s + s) := by ring
    _ ≤ G^[3] s := hG.dual_scalar_mul_le (hG.up hs (by norm_num)) h3s

theorem main_result_integrality_dependence (hE : integrality_dependence_statement) (hS : height_iteration_integrality) : hermitian_matrix_identities := by
  intro exists_orthogonal_nilpotent_element G hG iterated_exp_properties_hold s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M hΔ
  obtain ⟨hn, -, h_size_2, -, -, -, h_family_bound_2, -, h_ninth_comp, h_rel_bound_3⟩ := M.size
  obtain ⟨r₀, hr₀, h_nilpotent_4⟩ := hE exists_orthogonal_nilpotent_element L M.N n M.branch_scalar M.base M.rel M.Δ
    (by rw [base_evaluation_identity]; exact M.indep) (coordinates_are_integral M) M.closed M.relations hΔ
  have log_height_upper_bound_height_bounds_and_monotonicity := support_size_decreases hG s
  have hcard : M.N + (n + 1) + card (witt_polynomial_data_index_type M.N s n) ≤ G^[6] s := by
    have hc := index_type_card_bound M.N s n
    have house_pow_le_pow_house : 2 ^ M.N * (s + 1) ^ M.N ≤ 2 ^ s * (s + 1) ^ s :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h_family_bound_2) (Nat.pow_le_pow_right (by omega) h_family_bound_2)
    have := log_height_upper_bound_height_bounds_and_monotonicity.1
    omega
  have hbdd : ∀ j, main_estimates_and_descent (G^[6] s) (auxiliary_finset (s := s) M.rel M.base M.Δ j) :=
    fun j => height_bound_monotone_integrality_dependence log_height_upper_bound_height_bounds_and_monotonicity.2 (generator_height_bound _ _ _ h_family_bound_2 h_ninth_comp h_size_2 j)
  obtain ⟨res, h_result_11, iterated_exp_result, h_iterated_exp_result⟩ := hS G hG iterated_exp_properties_hold.2.1 (G^[6] s) M.N (n + 1) (witt_polynomial_data_index_type M.N s n)
    (auxiliary_finset (s := s) M.rel M.base M.Δ) (M.base ∘ Fin.succ) hcard hbdd
    ⟨r₀, hr₀, ideal_span_le_radical M.rel M.base M.Δ h_rel_bound_3 h_nilpotent_4⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h_iterated_exp_result
  set g_zero_eq := rename (M.base ∘ Fin.succ) res -
    ∑ j : Unit ⊕ {p : (B : Finset (Fin M.N)) × (B → Fin s) // p.1.card + (n + 2) = M.N},
      c (.inr j) * auxiliary_finset (s := s) M.rel M.base M.Δ (.inr j) with h_zero_set_bound_2
  have h0 : g_zero_eq = ∑ i : Fin s, c (.inl i) * M.rel i := by
    rw [h_zero_set_bound_2, ← hc, Fintype.sum_sum_type, add_sub_cancel_right]
    rfl
  refine ⟨{ res := res, rel := prepend_relation g_zero_eq M.rel, size := ?_, ne_zero := h_result_11, pull_zero := ?_, smooth := ?_ }⟩
  · refine height_bound_monotone_integrality_dependence ?_ iterated_exp_result
    rw [← Function.iterate_add_apply]
    exact hG.lift_iterate_monotone (by norm_num) le_rfl
  · rintro (_ | i)
    · simp [prepend_relation, h0, relation_vanishes_under_valuation]
    · exact relation_vanishes_under_valuation M i
  · intro k _ z hz h_denom_bound h_extra_2
    have norm_nonneg_z : aeval z g_zero_eq = 0 := hz 0
    rw [h_zero_set_bound_2, map_sub, Fintype.sum_sum_type, Fintype.sum_unique, map_add, sub_add_eq_sub_sub] at norm_nonneg_z
    have delta_ne_zero_4 : aeval z (c (.inr (.inl default)) * auxiliary_finset (s := s) M.rel M.base M.Δ (.inr (.inl default))) = 0 := by
      rw [map_mul]
      simp only [auxiliary_finset, aeval_rename]
      rw [h_denom_bound, mul_zero]
    rw [delta_ne_zero_4, sub_zero, sub_eq_zero, aeval_rename] at norm_nonneg_z
    rw [norm_nonneg_z] at h_extra_2
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa using h_extra_2)
    have hm := right_ne_zero_of_mul hp
    refine ⟨p.1.1, fun i => (p.1.2 i : ℕ) + 1, by rw [Fintype.card_fin]; exact p.2, ?_⟩
    have det_bound_divisibility : (Matrix.of fun i j : p.1.1 => aeval z (pderiv (j : Fin M.N)
        (prepend_relation g_zero_eq M.rel ((p.1.2 i : ℕ) + 1)))).det = aeval z (det_update_col_def M.rel p.1.1 fun i => (p.1.2 i : ℕ)) := by
      rw [det_update_col_def, AlgHom.map_det]; rfl
    rw [det_bound_divisibility]; exact hm

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.hermitian_matrix_identities

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data

public theorem trivial_placeholder_prop_i : transcendence_cone_existence.hermitian_matrix_identities :=
  hermitian_matrix_identities.main_result_integrality_dependence hermitian_matrix_identities.integrality_dependence_construction.integrality_dependence_main_result
    hermitian_matrix_identities.linear_system_degree_bounds.main_result_112

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
