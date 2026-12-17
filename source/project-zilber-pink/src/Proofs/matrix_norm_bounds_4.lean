import Proofs.p_adic_l_function_data

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.X
open Matrix Filter Topology
variable {A : Type} [NormedCommRing A] {κ κ' type_var : Type} {r s : ℝ}
theorem mono {M : Matrix κ' κ A} (h : seminorm_structure r M) (e : r ≤ s) : seminorm_structure s M := fun i j => (h i j).trans e
theorem integrable_zero_2 (h : 0 ≤ r) : seminorm_structure r (0 : Matrix κ' κ A) := fun i j => by simpa using h
theorem neg_2 {M : Matrix κ' κ A} (h : seminorm_structure r M) : seminorm_structure r (-M) := fun i j => by simpa using h i j
theorem map {B : Type} [NormedCommRing B] {M : Matrix κ' κ A} (f : A → B) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (h : seminorm_structure r M) :
    seminorm_structure r (M.map f) := fun i j => (hf _).trans (h i j)
theorem smul {M : Matrix κ' κ A} {a : A} (ha : ‖a‖ ≤ s) (h : seminorm_structure r M) : seminorm_structure (s * r) (a • M) := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul ha (h i j) (norm_nonneg _) ((norm_nonneg _).trans ha))
theorem one_2 [NormOneClass A] [DecidableEq κ] : seminorm_structure 1 (1 : Matrix κ κ A) := fun i j => by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem injectivity_outside_I {M : Matrix κ' κ A} (h : ∀ ε : ℝ, 0 < ε → seminorm_structure ε M) : M = 0 := by
  ext i j
  exact norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => by simpa using h ε e i j)
theorem matrix_norm_bound_limit {M : ℕ → Matrix κ' κ A} {L : Matrix κ' κ A} {b : ℕ → ℝ} (h : Tendsto M atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 r))
    (e : ∀ᶠ n in atTop, seminorm_structure (b n) (M n)) : seminorm_structure r L := fun i j =>
  le_of_tendsto_of_tendsto ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j).norm) hb (e.mono fun _ x => x i j)
theorem ultralimit [CompleteSpace A] (M : ℕ → Matrix κ' κ A) {C q : ℝ} (hq : q < 1) (h : ∀ n, seminorm_structure (C * q ^ n) (M (n + 1) - M n)) :
    ∃ L, Tendsto M atTop (𝓝 L) := by
  have : ∀ i j, ∃ l, Tendsto (fun n => M n i j) atTop (𝓝 l) := fun i j =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q C hq fun n => by
      rw [dist_comm, dist_eq_norm]; exact h n i j)
  choose L hL using this
  exact ⟨L, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hL i j⟩
theorem t_set_preserved_under_map {M : ℕ → Matrix κ' κ A} {L : Matrix κ' κ A} (f : A →+* A) (hf : ∀ x, ‖f x‖ = ‖x‖) (h : Tendsto M atTop (𝓝 L)) :
    Tendsto (fun n => (M n).map f) atTop (𝓝 (L.map f)) := by
  have c : Continuous f := (AddMonoidHomClass.isometry_of_norm f hf).continuous
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (c.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j)
theorem to_transfer_data {C q : ℝ} (h0 : 0 ≤ q) (hq : q < 1) : Tendsto (fun n : ℕ => C * q ^ n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hq).const_mul C
variable [IsUltrametricDist A]
theorem add {M N : Matrix κ' κ A} (h : seminorm_structure r M) (e : seminorm_structure r N) : seminorm_structure r (M + N) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (e i j))
theorem sub_2 {M N : Matrix κ' κ A} (h : seminorm_structure r M) (e : seminorm_structure r N) : seminorm_structure r (M - N) := by
  rw [sub_eq_add_neg]; exact add h (neg_2 e)
theorem finite_sum_in_subring {ι : Type} (t : Finset ι) (f : ι → A) (h0 : 0 ≤ r) (h : ∀ i ∈ t, ‖f i‖ ≤ r) : ‖∑ i ∈ t, f i‖ ≤ r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h0
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (t : Finset ι) (f : ι → Matrix κ' κ A) (h0 : 0 ≤ r) (h : ∀ i ∈ t, seminorm_structure r (f i)) : seminorm_structure r (∑ i ∈ t, f i) :=
  fun i j => by rw [Matrix.sum_apply]; exact finite_sum_in_subring t _ h0 fun k hk => h k hk i j
theorem mul [Fintype κ'] {M : Matrix type_var κ' A} {N : Matrix κ' κ A} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : seminorm_structure r M) (e : seminorm_structure s N) :
    seminorm_structure (r * s) (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact finite_sum_in_subring _ _ (mul_nonneg hr hs) fun k _ => (norm_mul_le _ _).trans (mul_le_mul (h i k) (e k j) (norm_nonneg _) hr)
theorem matrix_entrywise_bound_mul_left_unit [Fintype κ'] {M : Matrix type_var κ' A} {N : Matrix κ' κ A} (hs : 0 ≤ s) (h : seminorm_structure 1 M) (e : seminorm_structure s N) : seminorm_structure s (M * N) := by
  simpa using mul zero_le_one hs h e
theorem matrix_entrywise_bound_mul_right_unit [Fintype κ'] {M : Matrix type_var κ' A} {N : Matrix κ' κ A} (hr : 0 ≤ r) (h : seminorm_structure r M) (e : seminorm_structure 1 N) : seminorm_structure r (M * N) := by
  simpa using mul hr zero_le_one h e
theorem Z_satisfies_relation [NormOneClass A] [DecidableEq κ] {M : Matrix κ κ A} (hr : r ≤ 1) (h : seminorm_structure r (M - 1)) : seminorm_structure 1 M := by
  simpa using add (mono h hr) one_2
end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.X
