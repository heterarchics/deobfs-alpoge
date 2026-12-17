import Proofs.integral_height_embedding
import Proofs.padic_embedding_uniqueness
import Proofs.kernel_determinant_symmetry
import Proofs.norm_one_torsion_equiv
import Proofs.partial_solution_search
import Proofs.matrix_decomposition_solvability
import Proofs.modular_form_existence

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace matrix_quadratic_forms.solution_search_encoding

open NumberField Module Finset factorial_growth_bounds_and_computability

variable {n : ℕ} {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {β : Basis (Fin n) ℚ K} {T : Fin n →
    Matrix (Fin n) (Fin n) ℤ}
  {δ : Fin n → ℚ} {b k H ν : ℕ} {out : Finset (solution_encoding_type n)}

omit [NumberField K] in
private theorem integral_element_in_ring_of_integers_solution_search_encoding_3 (int : IsIntegral ℤ (encode_2 β δ)) :
    ∃ x : 𝓞 K, (x : K) = ∑ i, δ i • β i :=
  ⟨⟨_, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 int⟩, rfl⟩

theorem integral_norm_equiv_congruence_condition (int : IsIntegral ℤ (encode_2 β δ)) {g m : ℕ} {c : construction_data_structure_matrix_quadratic_forms g k m}
    (v : c.good_hypotheses K ν) (nine : 9 ∣ k)
    {A : proper_integral_group_obj K} (d : c.character_origin_condition A) :
      c.cover_condition K (2 * encode_2 β δ) ∧ c.table_class_structure K (3 * encode_2 β δ) ↔
      ∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), ‖E.e (encode_2 β δ)‖ = 1 → torsion_fixed_by_automorphism A w := by
  obtain ⟨x, hx⟩ := integral_element_in_ring_of_integers_solution_search_encoding_3 int
  rw [encode_2, ← hx]
  exact (and_congr (v.divisibility_equiv_coe d x) (v.triple_norm_condition nine (fun B _ _ => number_field_integral_group_algebra_solvability B) d x)).trans
    (norm_one_iff_double_triple x).symm

variable (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem discriminant_bound_via_embeddings : (discr K).natAbs ≤ diophantine_bound T δ b := by
  refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
  generalize hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M
  let c := (RingOfIntegers.basis K).reindex ((integralBasis K).indexEquiv β)
  let a (i) : 𝓞 K := ⟨β i, pairing_pattern_structure.basis_elements_are_integral_height_bounds_and_integral_basis table i⟩
  have t (i j) : (Algebra.traceMatrix ℤ a i j : ℚ) = Algebra.trace ℚ K (β i * β j) :=
    Algebra.coe_trace_int _
  have e := Algebra.discr_of_matrix_vecMul c (c.toMatrix a)
  rw [c.toMatrix_map_vecMul, discr_eq_discr] at e
  have z : Algebra.discr ℤ a ≠ 0 := Int.cast_ne_zero.1 ((((Int.castRingHom ℚ).map_det _).trans
    (congrArg Matrix.det (Matrix.ext t))).trans_ne (Algebra.discr_not_zero_of_basis ℚ β))
  have u := Matrix.det_le (abv := AbsoluteValue.abs) (A := Algebra.traceMatrix ℤ a)
    (x := n * M ^ 2) fun i j => by
    have := norm_sum_le_of_le univ (f := fun σ : K →ₐ[ℚ] ℂ => σ (β i * β j)) (n := fun _ =>
      (M ^ 2 : ℝ))
      fun σ _ => by
        rw [map_mul, norm_mul, sq]
        exact mul_le_mul (pairing_pattern_structure.embedding_abs_le_sum_abs_coeff table hM σ i)
          (pairing_pattern_structure.embedding_abs_le_sum_abs_coeff table hM σ j) (norm_nonneg _) (by positivity)
    rw [← trace_eq_sum_embeddings, ← t, sum_const, card_univ, AlgHom.card,
      finrank_eq_card_basis β] at this
    simp only [map_intCast, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    change |_| ≤ _
    exact_mod_cast this
  have := (Int.le_of_dvd (abs_pos.2 z) ((abs_dvd_abs _ _).2 (Dvd.intro_left _ e.symm))).trans u
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem threshold_diophantine_galois_triviality : ∀ z ∈ K, fixed_by_ring_autos_mod_p (diophantine_bound T δ b) z :=
  (discr_coprime_equivalence_holds K _).2 fun _ _ lt q =>
    lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K))
    (Int.natCast_dvd.1 q)).trans (discriminant_bound_via_embeddings table))

variable (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (encode_2 β δ))
include δ₀ int

theorem padic_norm_one_below_prime (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p)
    (hp : diophantine_bound T δ b < p) :
    ‖ι (encode_2 β δ)‖ = 1 ∧ ‖ι (2 * encode_2 β δ)‖ = 1 := by
  obtain ⟨x, hx⟩ := integral_element_in_ring_of_integers_solution_search_encoding_3 int
  have x₀ : x ≠ 0 :=
    fun o => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ (by simp [← hx, o])))
  rw [diophantine_bound, pairing_pattern_structure.left_mul_matrix_of_linear_combination table, ← Algebra.norm_eq_matrix_det, ← hx,
    ← Algebra.coe_norm_int, Rat.num_intCast] at hp
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {x}))
  rw [Ideal.absNorm_span_singleton] at hy
  have pos := Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 x₀ : Algebra.norm ℤ x ≠ 0)
  have unit {a : ℕ} (a₀ : 0 < a) (lt : a < p) : 1 ≤ ‖(a : PadicAlgCl p)‖ :=
    not_lt.1 fun o => (Nat.le_of_dvd a₀ (padic_norm_bounds.padic_algcl_nat_norm_lt_one_iff_dvd.1 o)).not_gt
      lt
  have one : ‖ι (encode_2 β δ)‖ = 1 := by
    have e := congrArg (fun z : 𝓞 K => ‖ι.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions) (algebraMap _ K z)‖) hy
    simp only [map_natCast, map_mul, norm_mul] at e
    rw [encode_2, ← hx]
    exact le_antisymm (theory_with_continuous_lub.norm_integer_embedding_le_one (ι.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) x)
      (((unit pos (by omega)).trans_eq e).trans
      (mul_le_of_le_one_right (norm_nonneg _) (theory_with_continuous_lub.norm_integer_embedding_le_one _ y)))
  rw [map_mul, norm_mul, one, mul_one, map_ofNat]
  exact ⟨rfl, le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 2) (unit (a := 2) (by decide) (by
    omega))⟩

omit table δ₀ in
theorem existence_of_good_algebra_from_congruence (nine : 9 ∣ k) (h : ∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : construction_data_structure_matrix_quadratic_forms g k m,
    c.good_hypotheses K ν ∧
    c.cover_condition K (2 * encode_2 β δ) ∧ c.table_class_structure K (3 * encode_2 β δ) ∧
      ∀ A : proper_integral_group_obj K, c.character_origin_condition A → compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A) :
    ∀ x ∈ out, ∃ A : proper_integral_group_obj K, cover_condition b (encode_2 β δ) A ∧ compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A :=
      fun x hx =>
  have ⟨_, hg, _, _, valid, two, three, trivial_cone_ring_equiv_extension⟩ := h x hx
  have ⟨A, dim, d, _⟩ := valid.shafarevich_from_lattice_data
  ⟨A, ⟨dim.trans_le hg, (integral_norm_equiv_congruence_condition int valid nine d).1 ⟨two, three⟩⟩, trivial_cone_ring_equiv_extension A d⟩

theorem main_extraction_with_factorial_bound {S : ℕ} (bound : bounded_height_number_field_structure (b + n) (diophantine_bound T δ b) S)
    (hk : (aux_func_bS_composition (b + n) S).factorial = k)
    (hH : aux_func_bnS_expansion (b + n) (diophantine_bound T δ b) S + 2 * scaled_tower_exponent_bound b k ^ 2 = H)
    (h : ∀ g ≤ b, ∀ m (c : construction_data_structure_matrix_quadratic_forms g k m), c.good_hypotheses K (diophantine_bound T δ b) →
      c.cover_condition K (2 * encode_2 β δ) →
      c.table_class_structure K (3 * encode_2 β δ) → c.choice_admissibility H → 2 * scaled_tower_exponent_bound g k ^ 2 ≤ H →
        ∃ x ∈ out, ∀ A : proper_integral_group_obj K, c.character_origin_condition A → compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A)
    (A : proper_integral_group_obj K) (good : cover_condition b (encode_2 β δ) A) : ∃ x ∈ out, compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A := by
  have := bound.transfer_structure_instance_solution_search_encoding K A (Nat.le_add_left 2 _) (by
    rw [finrank_eq_card_basis β, Fintype.card_fin, diophantine_bound]
    omega) (discriminant_bound_via_embeddings table)
    ⟨good.1.trans le_self_add, fun w E l => good.2 w E (padic_norm_one_below_prime table δ₀ int _ E.e l).1⟩
  rw [hk] at this
  obtain ⟨m, c, valid, small, d⟩ := this
  have le := le_self_add.trans hH.le
  obtain ⟨two, three⟩ := (integral_norm_equiv_congruence_condition int valid (hk ▸ nine_divides_factorial _ _) d).2 good.2
  exact (h _ good.1 m c valid two three ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P q =>
    ⟨q.1, q.2.1.trans le, fun i => (q.2.2.1 i).trans le,
      q.2.2.2⟩⟩ ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (tower_exponent_bound_monotone_in_first_argument (mul_ne_zero (by
        decide) valid.ne_zero) good.1)) 2)).trans
        (le_add_self.trans hH.le))).imp fun x q => ⟨q.1, q.2 A d⟩

end matrix_quadratic_forms.solution_search_encoding
