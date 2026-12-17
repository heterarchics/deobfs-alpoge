import Proofs.transcendence_basis_transfer_2
import Proofs.derivation_filtration
import Proofs.valuation_power_discriminant
import Proofs.valuation_ring_transcendence
set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_height_quasi_finite.C
open Set derivation_approximation_framework Filter
open reduction_valuation_roth (Over)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
open transcendence_bounded_freeness.Val (Top valuation_nonneg_of_nonzero)
open transcendence_main_conjectures.valuation_integral_closure_2.W (monomial_weight det_valuation_single_column_bound)
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ]

theorem build_step_result (z : σ → K) {a : K} (m : a ∈ Algebra.adjoin k (range z)) : ∀ᶠ c : ℕ in atTop, ∀ O, Over k O → O.valuation a ≤ ht z O ^ c := by
  induction m using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact (eventually_ne_atTop 0).mono fun c n O _ => (valuation_le_height z O i).trans (le_self_pow₀ (height_one_le_derivation_approximation_framework z O) n)
  | algebraMap r => exact .of_forall fun c O o => ((O.valuation_le_one_iff _).2 (o r)).trans (one_le_pow₀ (height_one_le_derivation_approximation_framework z O))
  | add x y _ _ p q => exact (p.and q).mono fun c h O o => O.valuation.map_add_le (h.1 O o) (h.2 O o)
  | mul x y _ _ p q =>
    obtain ⟨c, h⟩ := (p.and q).exists
    exact (eventually_ge_atTop (c + c)).mono fun c' l O o => by
      rw [map_mul]
      exact (mul_le_mul' (h.1 O o) (h.2 O o)).trans ((pow_add _ _ _).ge.trans (pow_le_pow_right₀ (height_one_le_derivation_approximation_framework z O) l))

theorem quotient_finite_rank {z : σ → K} (b : IsTranscendenceBasis k z) (τ : K) : ∀ᶠ c : ℕ in atTop, ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht ![τ] O ≤ ht z O ^ c := by
  obtain ⟨p, p0, e⟩ := b.isAlgebraic.isAlgebraic τ
  filter_upwards [(eventually_all_finset (Finset.range (p.natDegree + 1))).2 fun i _ => build_step_result z (p.coeff i).2] with c h
  refine ⟨p.leadingCoeff, fun q => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext q), fun O o => ?_⟩
  rcases le_total (O.valuation τ) 1 with l | l
  · exact (mul_le_of_le_one_right' (ht_monotone_in_diameter le_rfl (by simpa using l))).trans (h _ (Finset.self_mem_range_succ _) O o)
  refine (mul_le_mul' le_rfl (ht_monotone_in_diameter l (by simp))).trans (le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans_le l) p.natDegree))
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at e
  rw [mul_right_comm, ← map_pow, ← map_mul, ← O.valuation.map_neg, ← map_mul]
  refine (congrArg (fun x => O.valuation (x * τ)) e).ge.trans ?_
  rw [Finset.sum_mul]
  refine O.valuation.map_sum_le fun i n => ?_
  rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i (Finset.mem_range.2 ((Finset.mem_range.1 n).trans (Nat.lt_succ_self _))) O o) (pow_le_pow_right₀ l (Finset.mem_range.1 n))

theorem uniform_power_bound_for_valuation_units {O : ValuationSubring K} {l : K} (t : Top O l) {h : σ → K} (n : ∀ i, h i ≠ 0) : ∃ B : ℕ, ∀ i, l ^ B * h i ∈ O ∧ l ^ B / h i ∈ O := by
  have : ∀ y ≠ (0 : K), ∀ᶠ B : ℕ in atTop, l ^ B / y ∈ O := fun y y_is_nonzero => (t.2.2 y y_is_nonzero).elim fun m q => (eventually_ge_atTop m).mono fun B a =>
    (monomial_weight y_is_nonzero).2 ((map_pow _ _ _).trans_le ((pow_le_pow_of_le_one zero_le t.2.1.le a).trans q))
  exact (eventually_all.2 fun i => ((this _ (inv_ne_zero (n i))).mono fun B a => by rwa [div_inv_eq_mul] at a).and (this _ (n i))).exists

theorem stab_u (δ : Derivation k K K) {O : ValuationSubring K} (o : Over k O) {S : Set K} (h : ∀ a ∈ S, a ∈ O ∧ δ a ∈ Algebra.adjoin k S) :
    ∀ a ∈ Algebra.adjoin k S, a ∈ O ∧ δ a ∈ Algebra.adjoin k S := fun a m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨o r, (δ.map_algebraMap r).symm ▸ zero_mem _⟩
  | add x y _ _ p q => exact ⟨add_mem p.1 q.1, map_add δ x y ▸ add_mem p.2 q.2⟩
  | mul x y a b p q => exact ⟨mul_mem p.1 q.1, δ.leibniz x y ▸ add_mem (mul_mem a q.2) (mul_mem b p.2)⟩

theorem derivation_inverse_formula (δ : Derivation k K K) (h x : K) : h * δ x⁻¹ = -(h * δ x) * x⁻¹ ^ 2 ∧ h * δ x⁻¹ = -(h * δ x / x) * x⁻¹ ^ 1 := by
  rw [δ.leibniz_inv, smul_eq_mul]
  exact ⟨by ring, by ring⟩

theorem step_indicator_diff_orthogonal_pair_lattice_steps {O : ValuationSubring K} {g π X : K} {m : ℕ} (p : π ≠ 0) (h : O.valuation (g * π ^ (m - m ⌈/⌉ 0) / X) ≤ O.valuation π ^ m) : g / X ∈ O := by
  rw [ceilDiv_zero, Nat.sub_zero, mul_div_right_comm, map_mul, map_pow, mul_le_iff_le_one_left (pow_pos (valuation_nonneg_of_nonzero p) m)] at h
  exact (O.valuation_le_one_iff _).1 h

theorem flat {O : ValuationSubring K} {g J P : K} {m : ℕ} (j : J ≠ 0) (q : P ∈ O) (h : O.valuation g ≤ 1 * O.valuation J ^ m) : g / (J / P) ^ m ∈ O := by
  rw [div_pow, div_div_eq_mul_div, mul_div_right_comm]
  exact mul_mem ((monomial_weight (pow_ne_zero m j)).2 (by rwa [map_pow, ← one_mul (_ ^ m)])) (pow_mem q m)

theorem density_zero_filter {O : ValuationSubring K} {a f Θ X : K} {m : ℕ} (pair_zero_eq_encode_decode_state : f ≠ 0) (l : O.valuation a ≤ O.valuation f) (h : f * Θ ^ m / X ^ m ∈ O) : a / (X / Θ) ^ m ∈ O := by
  have := mul_mem ((monomial_weight pair_zero_eq_encode_decode_state).2 l) h
  rwa [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ pair_zero_eq_encode_decode_state, ← div_div_eq_mul_div, ← div_pow] at this

theorem sigma_tendsto_at_top {O : ValuationSubring K} {f : K} (pair_zero_eq_encode_decode_state : f ≠ 0) : f⁻¹ ∈ O ↔ 1 ≤ O.valuation f := by rw [← one_div, monomial_weight pair_zero_eq_encode_decode_state, map_one]

variable [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
theorem nonzero_discriminant_implies_nonzero_entries {u : σ → K} (h : wronskian_det_derivation_valuation_bounds_6 D u ≠ 0) (j : σ) : u j ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero j fun a => by simp [e])

variable [CharZero k] (fg : field_extension_finitely_generated k K) (teichmuller_rep_eval : tangent_space_structure z D)
include teichmuller_rep_eval
theorem exists_factor_nonzero_map : ∃ (y : Fin (Fintype.card σ) → K) (θ : K), IsTranscendenceBasis k y ∧ IntermediateField.adjoin k (insert θ (range y)) = ⊤ := by
  have := teichmuller_rep_eval.fin
  have := teichmuller_rep_eval.adjoin_separable
  obtain ⟨θ, h⟩ := Field.exists_primitive_element (IntermediateField.adjoin k (range z)) K
  refine ⟨z ∘ (Fintype.equivFin σ).symm, θ, (isTranscendenceBasis_equiv _).2 teichmuller_rep_eval.tb, ?_⟩
  rw [(Equiv.surjective _).range_comp, ← union_singleton, ← IntermediateField.adjoin_adjoin_left, h, IntermediateField.restrictScalars_top]
include fg
theorem eventually_prime_residue_ring_homomorphism (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (lifted_char_poly_eval : implies_full_data) (d2 : valuation_extension_property_derivation_approximation_framework) {h w : σ → K} {D' : σ → Derivation k K K} (f' : tangent_space_structure h D') {O : ValuationSubring K} {i : σ} (d : transcendence_basis_special_element k O w i)
    (log_cubed_bound : ∀ a c, O.valuation (h a * D' a c) ≤ O.valuation c) : ∃ π, uniform_random_variable O π ∧ ∀ m g, cone_small_valuation D O m g 1 → O.valuation (g / (wronskian_det_derivation_valuation_bounds_6 D h / ∏ a, h a) ^ m) ≤ O.valuation π ^ m := by
  obtain ⟨height_data_distance, -, ⟨π, un⟩, up, -⟩ := d2 k K fg σ O w i d
  refine ⟨π, un, fun m g a => ?_⟩
  obtain ⟨ring_int_embedding, ch⟩ := (lifted_char_poly_eval k K fg σ h f'.tb).2 z D teichmuller_rep_eval
  rw [(height_function_diameter_properties_from_analyticity k K fg σ z D teichmuller_rep_eval O height_data_distance).2.1 _ i m g 1 (up π un) (by rwa [Function.update_self]), one_mul, ch D' f'] at a
  have r := det_valuation_single_column_bound O (Matrix.of fun a b => D' a (Function.update w i π b)) h _ i (d2 k K fg σ O _ i (up π un)).2.1 fun a b => log_cubed_bound a _
  rw [Function.update_self] at r
  rw [div_eq_mul_inv, ← inv_pow, map_mul, map_pow]
  refine (mul_le_mul' a le_rfl).trans ?_
  rw [← mul_pow, ← map_mul, inv_div, mul_right_comm, mul_div_cancel₀ _ ring_int_embedding]
  exact pow_le_pow_left' r m

theorem defect_quantity (invert_coordinate : valuation_ring_division_property) {O O₁ : ValuationSubring K} (o : Over k O) (le : O ≤ O₁) (main_conclusion_quotients_generate_valuation_conditions : ∀ b ≠ 0, O₁.valuation b < 1 → Top O b) {m : ℕ} (m0 : 0 < m) {g : K} (degree_bound_s : g ≠ 0)
    (reg : derivation_on_ideal_derivation_extension_algebraic k O₁ → cone_small_valuation D O₁ m g 1) {h : σ → K} (ring_int_embedding : wronskian_det_derivation_valuation_bounds_6 D h ≠ 0) (l : O₁.valuation (g / (wronskian_det_derivation_valuation_bounds_6 D h / ∏ a, h a) ^ m) < 1) :
    ∃ (ε : K) (h : σ → K), wronskian_det_derivation_valuation_bounds_6 D h ≠ 0 ∧ Top O ε ∧ g / (ε * (wronskian_det_derivation_valuation_bounds_6 D h / ∏ a, h a)) ^ m ∈ O := by
  have nz : ∀ {h : σ → K}, wronskian_det_derivation_valuation_bounds_6 D h ≠ 0 → wronskian_det_derivation_valuation_bounds_6 D h / ∏ a, h a ≠ 0 := fun j => div_ne_zero j (Finset.prod_ne_zero_iff.2 fun a _ => nonzero_discriminant_implies_nonzero_entries j a)
  by_cases q : ∃ π, uniform_random_variable O₁ π
  swap
  · obtain ⟨a, a0, a1, a2⟩ := dvr_transcendence_basis_embedding.existence_of_distinguished_element.generic_fiber O₁ (fun π p0 p1 => by_contra fun n => q ⟨π, p0, p1, fun a b => not_lt.1 fun c => n ⟨a, b, c⟩⟩) (m + 1)
      (div_ne_zero degree_bound_s (pow_ne_zero _ (nz ring_int_embedding))) l
    refine ⟨a, h, ring_int_embedding, main_conclusion_quotients_generate_valuation_conditions a a0 a1, (O.valuation_le_one_iff _).1 (main_conclusion_quotients_generate_valuation_conditions _ (div_ne_zero degree_bound_s (pow_ne_zero _ (mul_ne_zero a0 (nz ring_int_embedding)))) (lt_of_le_of_lt ?_ a1)).2.1.le⟩
    rwa [mul_pow, mul_comm, ← div_div, map_div₀, map_pow, div_le_iff₀ (pow_pos (valuation_nonneg_of_nonzero a0) m), ← pow_succ']
  obtain ⟨π, p0, p1, p2⟩ := q
  have o₁ : Over k O₁ := fun c => le (o c)
  obtain ⟨u, hu, b⟩ := reg ⟨dvr_transcendence_basis_embedding.existence_of_distinguished_element.is_discrete_valuation_ring_of_valuation_powers O₁ (π := ⟨π, (O₁.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e)) ((O₁.valuation_lt_one_iff _).2 p1) fun x x0 => by
    have x0 : (x : K) ≠ 0 := fun e => x0 (Subtype.ext e)
    obtain ⟨M, c⟩ := (main_conclusion_quotients_generate_valuation_conditions π p0 p1).2.2 x x0
    exact dvr_transcendence_basis_embedding.existence_of_distinguished_element.power_2 O₁ p0 p2 M x x.2 ((map_pow _ _ _).ge.trans ((monomial_weight x0).1 (le ((monomial_weight x0).2 ((map_pow _ _ _).trans_le c))))), o₁⟩
  obtain ⟨n, e, h, δ, c, he, ring_int_embedding, s⟩ := invert_coordinate k K fg σ z D teichmuller_rep_eval O₁ o₁ π p0 u hu
  have e1 : ∀ j, O₁.valuation (e j) ≤ 1 := fun j => (O₁.valuation_le_one_iff _).2 (he j)
  have schwarz_lemma_monotonicity : ∏ j, e j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => c.ne.2 j
  have eval_fst_ring_hom : O₁.valuation (∏ j, e j) < 1 := by
    rw [map_prod]
    refine (Finset.prod_le_one fun j _ => e1 j).lt_of_ne fun q => p1.ne ?_
    rw [c.mon.1, map_prod]
    exact Finset.prod_eq_one fun j a => by rw [map_zpow₀, (Finset.prod_eq_one_iff_of_le_one fun j _ => e1 j).1 q j a, one_zpow]
  rw [log_cubed_bound, mul_div_assoc, monomial_weight (mul_ne_zero schwarz_lemma_monotonicity (nz ring_int_embedding))] at s
  have x0 := pow_ne_zero m (mul_ne_zero schwarz_lemma_monotonicity (nz ring_int_embedding))
  have x1 := (O₁.valuation_le_one_iff _).2 ((monomial_weight x0).2 (b.trans (by rw [one_mul, map_pow]; exact pow_le_pow_left' s m)))
  rcases O.mem_or_inv_mem (g / ((∏ j, e j) * (wronskian_det_derivation_valuation_bounds_6 D h / ∏ a, h a)) ^ m) with t | t
  · exact ⟨_, h, ring_int_embedding, main_conclusion_quotients_generate_valuation_conditions _ schwarz_lemma_monotonicity eval_fst_ring_hom, t⟩
  refine ⟨_, h, ring_int_embedding, main_conclusion_quotients_generate_valuation_conditions _ (mul_ne_zero schwarz_lemma_monotonicity (div_ne_zero degree_bound_s x0)) (by rw [map_mul]; exact (mul_le_of_le_one_right' x1).trans_lt eval_fst_ring_hom), ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  rw [mul_right_comm, mul_pow, ← div_div, pow_succ (_ / _), div_mul_cancel_right₀ (div_ne_zero degree_bound_s x0), ← inv_pow]
  exact pow_mem t m
end transcendence_main_conjectures.valuation_height_quasi_finite.C
