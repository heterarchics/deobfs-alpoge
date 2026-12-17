module
public import Proofs.entropy_step_convolution
public import Proofs.frobenius_twist_construction
public import Proofs.step_function_matrix_poly
public import Proofs.step_function_energy
import Proofs.zeta_frobenius_convergence
import Proofs.step_projection_volume
import Proofs.step_function_transforms

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3}

theorem proportional_vectors_in_field {K : Type} [Field K] {x y : K × K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.1 * y.2 = x.2 * y.1) : ∃ c : K, c ≠ 0 ∧ x = c • y := by
  by_cases h2 : y.2 = 0
  · have h1 : y.1 ≠ 0 := fun h1 => hy (Prod.ext h1 h2)
    have hx2 : x.2 = 0 := by
      have h' : x.2 * y.1 = 0 := by rw [← h, h2, mul_zero]
      exact (mul_eq_zero.1 h').resolve_right h1
    refine ⟨x.1 / y.1, fun hc => hx (Prod.ext ?_ hx2), Prod.ext ?_ ?_⟩
    · rcases div_eq_zero_iff.1 hc with h' | h'
      · exact h'
      · exact absurd h' h1
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [h2, mul_zero]
      exact hx2
  · refine ⟨x.2 / y.2, fun hc => hx ?_, Prod.ext ?_ ?_⟩
    · have hx2 : x.2 = 0 := by
        rcases div_eq_zero_iff.1 hc with h' | h'
        · exact h'
        · exact absurd h' h2
      have h' : x.1 * y.2 = 0 := by rw [h, hx2, zero_mul]
      exact Prod.ext ((mul_eq_zero.1 h').resolve_right h2) hx2
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h2]
      exact h
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_cancel₀ _ h2]

theorem one_point_nonzero_additive_combinatorics_sieve {K : Type} [Field K] (s : OnePoint K) : matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]
  | coe a => simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]

theorem coprime_int_pair_nonzero_mod_p {K : Type} [Field K] (P : ℕ) [CharP K P] (hP : P ≠ 1) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  have h1 : (p.1 : K) = 0 := congrArg Prod.fst h
  have h2 : (p.2 : K) = 0 := congrArg Prod.snd h
  rw [CharP.intCast_eq_zero_iff K P] at h1 h2
  obtain ⟨a, b, hab⟩ := hp
  have h3 : (P : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
  exact hP (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h3)

theorem matrix_map_entrywise {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] (t : Matrix m n ℤ) (i : m) (j : n) :
    matrix_map_int_to_ring K t i j = (t i j : K) := by
  simp [matrix_map_int_to_ring]

theorem det_one_preserved_under_field_map {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (h : t.det = 1) :
    (matrix_map_int_to_ring K t).det = 1 := by
  have e : matrix_map_int_to_ring K t = (Int.castRingHom K).mapMatrix t := by
    ext i j
    simp [matrix_map_entrywise]
  rw [e, ← RingHom.map_det, h, map_one]

def build_diophantine_approx_data {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k where
  g v := matrix_map_int_to_ring ℚ (parameterized_level_map v)
  det v := by
    rw [det_one_preserved_under_field_map _ (det_bound_divisibility v)]
    exact one_ne_zero
  reduced_matrix_construction v w hvw := by
    simp only [matrix_map_entrywise]
    exact_mod_cast sub_ne_zero.1 (hap hvw)
  z := y
  R _ := R
  int := hy

theorem filter_zero_eq_self {L : Type*} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) : x.translate_step 0 = x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by simp)

theorem integrality_transfer {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {z : M.F} {R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) :
    step_function_threshold_probabilistic_independence_bounds z R := by
  refine ⟨h.2.1, fun a ha => ?_⟩
  rw [h.1 a]
  refine le_antisymm ?_ bot_le
  rw [← h.2.2]
  apply z.anti
  have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := h1
  exact_mod_cast h2

theorem proportional_vectors_same_value {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {x y : K × K}
    (hx : x ≠ 0) (hy : D.twisted_all_steps_in_complement y) (h : x.1 * y.2 = x.2 * y.1) : D.mk_step_function_data.support_pair x = D.support_pair y := by
  obtain ⟨c, hc, rfl⟩ := proportional_vectors_in_field hx hy.1 h
  rw [matrix_step_filtration_foundations.shift_under_embedding D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [filter_zero_eq_self]) (fun w hw => absurd (Set.mem_range_self w) hw) y c hc]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, filter_zero_eq_self]
  exact matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid D hy
theorem coprime_pair_in_kernel {k : ℕ} {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) (R : ℕ) (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) :
    (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R hy).twisted_all_steps_in_complement (int_pair_to_rat_pair p) := by
  refine ⟨coprime_int_pair_nonzero_mod_p 0 zero_ne_one hp, fun v => ?_⟩
  show matrix_map_int_to_ring ℚ (parameterized_level_map v) 0 0 * (p.1 : ℚ) + matrix_map_int_to_ring ℚ (parameterized_level_map v) 0 1 * (p.2 : ℚ) ≠ 0
  rw [matrix_map_entrywise, matrix_map_entrywise]
  exact_mod_cast hoff v

theorem fibonacci_eval_on_kernel_vector {k : ℕ} {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, (parameterized_level_map v 0 0 : ℚ) * (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)).1 + (parameterized_level_map v 0 1 : ℚ) * (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)).2 = 0)
    {N : Finset (OnePoint ℚ)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z (nd v)) R) {s : OnePoint ℚ} (hs : (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 * p.2 = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).2 * p.1) :
    evaluate_at_onepoint N z R s = (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => z (nd v)) R hz).support_pair (int_pair_to_rat_pair p) := by
  rw [weighted_sum_via_enumeration (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show matrix_map_int_to_ring ℚ (parameterized_level_map v) 0 0 * (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)).1 + matrix_map_int_to_ring ℚ (parameterized_level_map v) 0 1 * (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)).2 = 0
      rw [matrix_map_entrywise, matrix_map_entrywise]
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact proportional_vectors_same_value _ (one_point_nonzero_additive_combinatorics_sieve s) (coprime_pair_in_kernel det_bound_divisibility hap hp hoff _ R hz) hs

end additive_combinatorics_sieve
