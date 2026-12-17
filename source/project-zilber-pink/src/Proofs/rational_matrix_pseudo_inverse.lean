import Proofs.centralizer_adjoin_approximation
import Proofs.rational_bounded_decomposition
import Proofs.bounded_denominator_span_powers

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.centralizer_adjoin_approximation
open Matrix Finset
open fast_growing_bounds_algebraic (rational_bounded_by)
open fast_growing_bounds_algebraic.B (bounded_at_level matrix_entry_bound_diophantine_approximation_bounds_7 bounded_monotone_monotonicity_growth_bounds)
open approximation_growth_bounds (growth_param_conditions E le_R_implies_le_E)
open scoped Pointwise
def pseudo_inverse_existence : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), growth_param_conditions R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, rational_bounded_by R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, rational_bounded_by (E 1 R) (G i j)
def bounded_rational_matrix_shadowing_orbit_matrix_bounds {α β : Type} (k Q : ℕ) (x : Matrix α β ℚ) : Prop := ∀ i j, rational_bounded_by (E k Q) (x i j)
variable {n k l Q : ℕ} {α β γ : Type} {ψ a : M n ℚ} {U : Submodule ℚ (M n ℚ)} {S : Set (M n ℚ)}
theorem bounded_rational_matrix_shadowing_orbit_matrix_bounds.mono {x : Matrix α β ℚ} (h : bounded_rational_matrix_shadowing_orbit_matrix_bounds k Q x) (e : k ≤ l := by omega) : bounded_rational_matrix_shadowing_orbit_matrix_bounds l Q x := fun i j => bounded_monotone_monotonicity_growth_bounds (h i j) (approximation_growth_bounds.E_mono_left e Q)
theorem bounded_rational_matrix_shadowing_orbit_matrix_bounds.ad_mul_vec_swap_right {x : Matrix α β ℚ} (h : bounded_rational_matrix_shadowing_orbit_matrix_bounds k Q x) : matrix_entry_bound_diophantine_approximation_bounds_7 0 (E k Q) x := fun i j => .le_of_le_R (h i j) le_rfl
theorem algebraic_element.lift_factorization_existence {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : algebraic_element U b b') (h' : algebraic_element U d d') {N : Type}
    [AddCommGroup N] [Module ℚ N] (β : M n ℚ →ₗ[ℚ] M n ℚ →ₗ[ℚ] N) : ∑ i, β (b i) (b' i) = ∑ j, β (d j) (d' j) := by
  rw [sum_congr rfl fun i _ => congrArg (β · (b' i)) (h'.e _ (h.m i)).symm, sum_congr rfl fun j _ => congrArg (β (d j)) (h.e' _ (h'.m' j)).symm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, trace_mul_comm (b _)]
  exact sum_comm
theorem algebraic_element.dual_pair_sum_mul_invariance {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : algebraic_element U b b') (h' : algebraic_element U d d') (y : M n ℚ) :
    ∑ i, b i * y * b' i = ∑ j, d j * y * d' j := h.lift_factorization_existence h' (LinearMap.mul ℚ _ ∘ₗ LinearMap.mulRight ℚ y)
theorem span_powers_eq_adjoin (S : Set (M n ℚ)) : Submodule.span ℚ (insert 1 S ^ (n * n)) = (Algebra.adjoin ℚ S).toSubmodule :=
  le_antisymm (Submodule.span_le.2 (monoid_power_property_induction (P := fun _ x => x ∈ Algebra.adjoin ℚ S) (one_mem _) (fun _ _ _ r p =>
    mul_mem p (r.elim (fun e => e ▸ one_mem _) fun e => Algebra.subset_adjoin e)) _)) (lift_matrix_invariance S (by simp [Module.finrank_matrix]))
variable (g : growth_param_conditions Q)
include g
theorem construct_submodule_family {x : Matrix α β ℚ} {j : ℕ} (h : matrix_entry_bound_diophantine_approximation_bounds_7 j (E k Q) x) (e : j ≤ 99 := by omega) : bounded_rational_matrix_shadowing_orbit_matrix_bounds (k + 1) Q x := fun i j => (h i j).approximate_function g e
theorem bound_mul_diophantine_approximation_bounds_7 [Fintype β] (c : Fintype.card β ≤ Q) {x : Matrix α β ℚ} {y : Matrix β γ ℚ} (u : bounded_rational_matrix_shadowing_orbit_matrix_bounds k Q x) (v : bounded_rational_matrix_shadowing_orbit_matrix_bounds k Q y) :
    bounded_rational_matrix_shadowing_orbit_matrix_bounds (k + 1) Q (x * y) := construct_submodule_family g (matrix_entry_bound_diophantine_approximation_bounds_7.mul (g.E k) (le_R_implies_le_E k c) u.ad_mul_vec_swap_right v.ad_mul_vec_swap_right)
theorem bound_sum_fintype {r : ℕ} (c : r ≤ Q) {f : Fin r → Matrix α β ℚ} (u : ∀ i, bounded_rational_matrix_shadowing_orbit_matrix_bounds k Q (f i)) : bounded_rational_matrix_shadowing_orbit_matrix_bounds (k + 1) Q (∑ i, f i) :=
  construct_submodule_family g (matrix_entry_bound_diophantine_approximation_bounds_7.height_sum_le_bounded_arithmetic_instances_3 (g.E k) (le_R_implies_le_E k ((Fintype.card_fin r).trans_le c)) fun i => (u i).ad_mul_vec_swap_right)
theorem house_one_le_one_house_function_and_theta_polynomials [DecidableEq α] : bounded_rational_matrix_shadowing_orbit_matrix_bounds (k + 1) Q (1 : Matrix α α ℚ) := construct_submodule_family g (matrix_entry_bound_diophantine_approximation_bounds_7.one_2 (j := 0))
theorem pred_pseudoinverse (lin : pseudo_inverse_existence) [Fintype α] [Fintype β] (c : Fintype.card α ≤ Q) (d : Fintype.card β ≤ Q) {A : Matrix α β ℚ} (h : bounded_rational_matrix_shadowing_orbit_matrix_bounds k Q A) :
    ∃ G : Matrix β α ℚ, A * G * A = A ∧ bounded_rational_matrix_shadowing_orbit_matrix_bounds (k + 1) Q G := lin _ _ _ A (g.E k) (le_R_implies_le_E k c) (le_R_implies_le_E k d) h
variable (h_size_bound_9 : n * n ≤ Q)
include h_size_bound_9
omit g in
theorem small_nats_distinct_mod_p_private : Fintype.card (Fin n) ≤ Q := (Fintype.card_fin n).trans_le ((Nat.le_mul_self n).trans h_size_bound_9)
theorem factorial_power_bound_inductive_growth_and_conjugacy_bounds {x y : M n ℚ} (u : bounded_rational_matrix_shadowing_orbit_matrix_bounds k Q x) (v : bounded_rational_matrix_shadowing_orbit_matrix_bounds k Q y) : bounded_rational_matrix_shadowing_orbit_matrix_bounds (k + 1) Q (x * y) := bound_mul_diophantine_approximation_bounds_7 g (small_nats_distinct_mod_p_private h_size_bound_9) u v
theorem pred_trace {x : M n ℚ} (u : bounded_rational_matrix_shadowing_orbit_matrix_bounds k Q x) : rational_bounded_by (E (k + 1) Q) x.trace :=
  (bounded_at_level.height_sum_le_bounded_arithmetic_instances_3 (g.E k) (.le_of_le_R (le_R_implies_le_E k (small_nats_distinct_mod_p_private h_size_bound_9))) fun i => u.ad_mul_vec_swap_right i i).approximate_function g
theorem log_ratio_expr (h : ∀ s ∈ S, bounded_rational_matrix_shadowing_orbit_matrix_bounds 0 Q s) : ∀ x ∈ insert 1 S ^ (n * n), bounded_rational_matrix_shadowing_orbit_matrix_bounds 2 Q x := fun x p i j => bounded_monotone_monotonicity_growth_bounds
  ((monoid_power_property_induction (P := fun j x => matrix_entry_bound_diophantine_approximation_bounds_7 (4 * j) Q x) matrix_entry_bound_diophantine_approximation_bounds_7.one_2 (fun _ _ _ r p => matrix_entry_bound_diophantine_approximation_bounds_7.mul g (small_nats_distinct_mod_p_private h_size_bound_9) p (r.elim (fun e => e ▸ matrix_entry_bound_diophantine_approximation_bounds_7.one_2) fun e =>
    (h _ e).ad_mul_vec_swap_right.mono (Nat.zero_le _))) _ x p i j).bound_witness g) ((approximation_growth_bounds.iterated_op_monotone (by omega) Q).trans (approximation_growth_bounds.ultrafilter_prod g h_size_bound_9))
variable (lin : pseudo_inverse_existence)
include lin
theorem dual_basis_from_span {T : Set (M n ℚ)} (e : Submodule.span ℚ T = U) (nd : state_type_bounded_approximation_arrays U) (h : ∀ x ∈ T, bounded_rational_matrix_shadowing_orbit_matrix_bounds k Q x) :
    ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ, algebraic_element U b b' ∧ ∀ i, b i ∈ T ∧ bounded_rational_matrix_shadowing_orbit_matrix_bounds (k + 5) Q (b' i) := by
  obtain ⟨r, l, v, m, rfl⟩ : ∃ r ≤ Q, ∃ v : Fin r → M n ℚ, (∀ i, v i ∈ T) ∧ Submodule.span ℚ (Set.range v) = U :=
    (Submodule.exists_fun_fin_finrank_span_eq ℚ T).elim fun v p => ⟨_, (Submodule.finrank_le _).trans
      (by simpa [Module.finrank_matrix] using h_size_bound_9), v, p.1, p.2.1.trans e⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : M r ℚ, Γ = of fun i j => (v i * v j).trace := ⟨_, rfl⟩
  have c := (Fintype.card_fin r).trans_le l
  obtain ⟨G, g1, g2⟩ := pred_pseudoinverse g lin c c (A := Γ) (k := k + 2) (by subst hΓ; exact fun i j => pred_trace g h_size_bound_9 (factorial_power_bound_inductive_growth_and_conjugacy_bounds g h_size_bound_9 (h _ (m i)) (h _ (m j))))
  have s : ∀ c : Fin r → ℚ, ∑ i, c i • v i ∈ Submodule.span ℚ (Set.range v) := fun c =>
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have t : ∀ (c : Fin r → ℚ) j, (v j * ∑ i, c i • v i).trace = (Γ *ᵥ c) j := fun c j => by
    simp only [hΓ, mul_sum, mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (c _)]
  have z : ∀ (G : M r ℚ) c, Γ * G * Γ = Γ → ∑ i, (G *ᵥ Γ *ᵥ c) i • v i = ∑ i, c i • v i := fun G c p => sub_eq_zero.1
    (nd _ (sub_mem (s _) (s _)) fun y r => by
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 r
      rw [trace_mul_comm, sum_mul, trace_sum]
      exact sum_eq_zero fun j _ => by
        rw [smul_mul_assoc, trace_smul, mul_sub, trace_sub, t, t, mulVec_mulVec, mulVec_mulVec, p, sub_self, smul_zero])
  refine ⟨r, l, v, fun i => ∑ j, G i j • v j, ⟨fun i => Submodule.subset_span ⟨i, rfl⟩, fun i => s _, fun x p => ?_, fun x p => ?_⟩,
    fun i => ⟨m i, bound_sum_fintype g l fun j => construct_submodule_family g (matrix_entry_bound_diophantine_approximation_bounds_7.smul (g2.ad_mul_vec_swap_right i j) ((h _ (m j)).mono (l := k + 3)).ad_mul_vec_swap_right)⟩⟩ <;>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 p
  · refine (sum_congr rfl fun i _ => congrArg (· • v i) ?_).trans (z G c g1)
    rw [sum_mul, trace_sum]
    exact sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, t]; rfl
  have y : Γᵀ = Γ := hΓ ▸ Matrix.ext fun i j => trace_mul_comm (v j) (v i)
  refine Eq.trans ?_ (z Gᵀ c (by simpa only [transpose_mul, y, Matrix.mul_assoc] using congrArg transpose g1))
  simp only [t]
  generalize Γ *ᵥ c = u
  simp only [smul_sum, smul_smul, mulVec, dotProduct, transpose_apply, sum_smul, mul_comm (u _)]
  exact sum_comm
theorem dual_basis_adjoin (nd : state_type_bounded_approximation_arrays (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, bounded_rational_matrix_shadowing_orbit_matrix_bounds 0 Q s) : ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ,
    algebraic_element (Algebra.adjoin ℚ S).toSubmodule b b' ∧ ∀ i, b i ∈ insert 1 S ^ (n * n) ∧ bounded_rational_matrix_shadowing_orbit_matrix_bounds 7 Q (b i) ∧ bounded_rational_matrix_shadowing_orbit_matrix_bounds 7 Q (b' i) := by
  obtain ⟨r, l, b, b', c, p⟩ := dual_basis_from_span g h_size_bound_9 lin (span_powers_eq_adjoin S) nd (log_ratio_expr g h_size_bound_9 h)
  exact ⟨r, l, b, b', c, fun i => ⟨(p i).1, (log_ratio_expr g h_size_bound_9 h _ (p i).1).mono, (p i).2⟩⟩
theorem exists_invertible_central_element (f : symplectic_structure ψ a) {r : ℕ} (l : r ≤ Q) {b b' : Fin r → M n ℚ} (h : algebraic_element (B a).toSubmodule b b') (p : ∀ i, bounded_rational_matrix_shadowing_orbit_matrix_bounds 7 Q (b i) ∧ bounded_rational_matrix_shadowing_orbit_matrix_bounds 7 Q (b' i)) :
    ∃ ν, (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1 ∧ (∀ x ∈ B a, Commute x ν) ∧ bounded_rational_matrix_shadowing_orbit_matrix_bounds 13 Q ν := by
  obtain ⟨_, d, d', ν, c, n1, shift_two⟩ := f.nonunit_iff_valuation_lt_one
  have e : ∑ k, (∑ i, b i * d k * b' i) * d' k = ∑ k, (∑ i, b i * b k * b' i) * b' k := by
    simpa [sum_mul] using c.lift_factorization_existence h (LinearMap.mul ℚ _ ∘ₗ ∑ i, LinearMap.mulLeftRight ℚ (b i, b' i))
  simp only [c.dual_pair_sum_mul_invariance h, e] at n1
  obtain ⟨G, g1, g2⟩ := pred_pseudoinverse g lin (small_nats_distinct_mod_p_private h_size_bound_9) (small_nats_distinct_mod_p_private h_size_bound_9) (bound_sum_fintype g l fun k => factorial_power_bound_inductive_growth_and_conjugacy_bounds g h_size_bound_9 (bound_sum_fintype g l fun i =>
    factorial_power_bound_inductive_growth_and_conjugacy_bounds g h_size_bound_9 (factorial_power_bound_inductive_growth_and_conjugacy_bounds g h_size_bound_9 (p i).1 (p k).1) (p i).2.mono) (p k).2.mono)
  refine ⟨ν, n1, shift_two, (?_ : G = ν) ▸ g2⟩
  have := congrArg (ν * · * ν) g1
  simp only [← mul_assoc, mul_eq_one_comm.1 n1, one_mul] at this
  rwa [mul_assoc, n1, mul_one] at this
theorem scalar_mul_map_into_subring (le : Algebra.adjoin ℚ S ≤ B a) (nd : state_type_bounded_approximation_arrays (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, bounded_rational_matrix_shadowing_orbit_matrix_bounds 0 Q s) {x : M n ℚ}
    (p : x ∈ Algebra.adjoin ℚ S) (s : bounded_rational_matrix_shadowing_orbit_matrix_bounds 15 Q x) {c : ℕ} (l : E 17 Q < c) (R : Type) [Ring R] [Algebra ℚ R] (Λ : Subring R)
    (κ : M n ℚ →ₗ[ℚ] R) (q : ℕ) (o : κ 1 = 1) (k : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y) (d : c.factorial ∣ q)
    (u : ∀ s ∈ S, q • κ s ∈ Λ) : q ^ c • κ x ∈ Λ := by
  obtain ⟨r, -, b, b', e, w⟩ := dual_basis_adjoin g h_size_bound_9 lin nd h
  rw [← e.e x p, map_sum, smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := bounded_denominator_factorial_clears ((pred_trace g h_size_bound_9 (factorial_power_bound_inductive_growth_and_conjugacy_bounds g h_size_bound_9 (w i).2.2.mono s)).2.trans l.le)
  obtain ⟨t, ht⟩ : c.factorial * q ^ (n * n) ∣ q ^ c := (Nat.mul_dvd_mul_right d _).trans
    ((pow_succ' q _).symm.dvd.trans (pow_dvd_pow q ((le_R_implies_le_E 17 h_size_bound_9).trans_lt l)))
  have := (monoid_power_property_induction (P := fun j x => x ∈ B a ∧ q ^ j • κ x ∈ Λ) ⟨one_mem _, by rw [pow_zero, one_smul, o]; exact one_mem _⟩ (fun j x s r p => by
    have v : s ∈ B a ∧ q • κ s ∈ Λ := r.elim (fun e => e ▸ ⟨one_mem _, o ▸ nsmul_mem (one_mem _) q⟩) fun e =>
      ⟨le (Algebra.subset_adjoin e), u s e⟩
    exact ⟨mul_mem p.1 v.1, by simpa only [k p.1 v.1, smul_mul_smul_comm, pow_succ] using mul_mem p.2 v.2⟩) _ _ (w i).1).2
  rw [ht, mul_comm, mul_smul, mul_smul, map_smul, smul_comm (q ^ (n * n)), ← smul_assoc c.factorial, hz, Int.cast_smul_eq_zsmul]
  exact nsmul_mem (zsmul_mem this z) t
theorem centralizer_span_property {ι : Type} [Fintype ι] (c : Fintype.card ι * (n * n) ≤ Q) {s : ι → M n ℚ} (h : ∀ i, bounded_rational_matrix_shadowing_orbit_matrix_bounds 0 Q (s i)) {x : M n ℚ}
    (p : x ∈ Subalgebra.centralizer ℚ (Set.range s)) :
    x ∈ Submodule.span ℚ {y | y ∈ Subalgebra.centralizer ℚ (Set.range s) ∧ bounded_rational_matrix_shadowing_orbit_matrix_bounds 6 Q y} := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (ι × Fin n × Fin n) (Fin n × Fin n) ℚ,
    A = of fun i p => (s i.1 * single p.1 p.2 1 - single p.1 p.2 1 * s i.1 : M n ℚ) i.2.1 i.2.2 := ⟨_, rfl⟩
  have o : ∀ i j, bounded_rational_matrix_shadowing_orbit_matrix_bounds 1 Q (single i j 1 : M n ℚ) := fun i j => construct_submodule_family g (j := 0) fun _ _ => bounded_at_level.ite_bound _ bounded_at_level.one_2
  have c' : Fintype.card (ι × Fin n × Fin n) ≤ Q := by simpa using c
  obtain ⟨G, g1, g2⟩ := pred_pseudoinverse g lin c' (by simpa using h_size_bound_9) (A := A) (k := 3) (hA ▸ fun i p =>
    construct_submodule_family g (matrix_entry_bound_diophantine_approximation_bounds_7.sub_2 (factorial_power_bound_inductive_growth_and_conjugacy_bounds g h_size_bound_9 (h _).mono (o _ _)).ad_mul_vec_swap_right (factorial_power_bound_inductive_growth_and_conjugacy_bounds g h_size_bound_9 (o _ _) (h _).mono).ad_mul_vec_swap_right) (by omega) _ _)
  have a3 : bounded_rational_matrix_shadowing_orbit_matrix_bounds 4 Q A := hA ▸ fun i p => (construct_submodule_family g (matrix_entry_bound_diophantine_approximation_bounds_7.sub_2 (factorial_power_bound_inductive_growth_and_conjugacy_bounds g h_size_bound_9 (h _).mono (o _ _)).ad_mul_vec_swap_right (factorial_power_bound_inductive_growth_and_conjugacy_bounds g h_size_bound_9 (o _ _) (h _).mono).ad_mul_vec_swap_right)).mono
    (by omega) _ _
  have volume_bound_measure : ∀ y : M n ℚ, y ∈ Subalgebra.centralizer ℚ (Set.range s) ↔ A *ᵥ (fun p => y p.1 p.2) = 0 := fun y => by
    have : ∀ i, (A *ᵥ fun p => y p.1 p.2) i = (s i.1 * y - y * s i.1 : M n ℚ) i.2.1 i.2.2 := fun i => by
      have e : y = ∑ p : Fin n × Fin n, y p.1 p.2 • single p.1 p.2 (1 : ℚ) := by
        simpa [Fintype.sum_prod_type] using matrix_eq_sum_single y
      conv_rhs => rw [e]
      simp only [hA, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, ← sum_sub_distrib, ← smul_sub, Matrix.sum_apply, Matrix.smul_apply,
        mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _ _)]
    exact ⟨fun r => funext fun i => (this i).trans (congrFun₂ (sub_eq_zero.2 (r _ ⟨i.1, rfl⟩)) _ _), fun r => Set.forall_mem_range.2
      fun i => sub_eq_zero.1 (Matrix.ext fun u v => (this (i, u, v)).symm.trans (congrFun r _))⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 1 - G * A := ⟨_, rfl⟩
  have e1 : A * P = 0 := by rw [hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, g1, sub_self]
  have e2 : P *ᵥ (fun p => x p.1 p.2) = fun p => x p.1 p.2 := by
    rw [hP, sub_mulVec, one_mulVec, ← mulVec_mulVec, (volume_bound_measure x).1 p, mulVec_zero, sub_zero]
  have g_inverse_lipschitz : bounded_rational_matrix_shadowing_orbit_matrix_bounds 6 Q P := hP ▸ construct_submodule_family g (matrix_entry_bound_diophantine_approximation_bounds_7.sub_2 matrix_entry_bound_diophantine_approximation_bounds_7.one_2 (bound_mul_diophantine_approximation_bounds_7 g c' g2 a3).ad_mul_vec_swap_right)
  rw [show x = ∑ q : Fin n × Fin n, x q.1 q.2 • of fun i j => P (i, j) q from Matrix.ext fun i j => (congrFun e2 (i, j)).symm.trans (by
    simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_comm (x _ _)])]
  exact sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(volume_bound_measure _).2 (funext fun i => congrFun₂ e1 i q), fun _ _ => g_inverse_lipschitz _ _⟩)

end almost_complex_lattice_automorphic.centralizer_adjoin_approximation
