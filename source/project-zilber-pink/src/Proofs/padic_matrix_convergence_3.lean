import Proofs.rational_matrix_cast_compat_2
import Proofs.conjugation_idempotent_decomp

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem local_integrality_criterion {x : Matrix ι ι ℚ} (h : ∀ (l : ℕ) [Fact l.Prime], semiconj_map ℚ_[l] x ∈ p_adic_integer_matrix_subring l) : is_integer_matrix_integer_matrix_properties x := fun i j => by
  refine ⟨(x i j).num, Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l p d => ?_)⟩
  have := Fact.mk p
  exact (PadicInt.norm_natCast_lt_one_iff.2 d).ne (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den _ (h l i j)))
section
variable {l : ℕ} [Fact l.Prime]
theorem unit_in_padic_integers {a : ℕ} (h : ¬l ∣ a) : (a : ℚ_[l])⁻¹ ∈ PadicInt.subring l := by
  rw [PadicInt.mem_subring_iff, norm_inv, Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h), inv_one]
theorem padic_integer_approximation {c : ℚ_[l]} (h : c ∈ PadicInt.subring l) (a : ℕ) : ∃ (t : ℤ), ∃ z ∈ PadicInt.subring l, c = t + l ^ a * z := by
  obtain ⟨x, rfl⟩ : ∃ x : ℤ_[l], (x : ℚ_[l]) = c := ⟨⟨c, h⟩, rfl⟩
  obtain ⟨n, z, e⟩ : ∃ (n : ℕ) (z : ℤ_[l]), z * (l : ℤ_[l]) ^ a = x - n :=
    ⟨_, Ideal.mem_span_singleton'.1 (PadicInt.appr_spec a x)⟩
  have : (z : ℚ_[l]) * l ^ a = x - n := by exact_mod_cast congrArg (fun y : ℤ_[l] => (y : ℚ_[l])) e
  exact ⟨n, z, z.2, by rw [Int.cast_natCast]; linear_combination -this⟩
theorem padic_tendsto_zero {f : ℕ → ℤ} (h : ∀ k, ((l ^ k : ℕ) : ℤ) ∣ f k) : Tendsto (fun k => (f k : ℚ_[l])) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun k => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (l : ℚ_[l])) Padic.norm_p_lt_one)
  obtain ⟨c, e⟩ := h k
  rw [e]; push_cast; rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one c)
abbrev complex_norm_bound (l : ℕ) [Fact l.Prime] : Matrix ι ι ℤ →+* Matrix ι ι ℚ_[l] := (Int.castRingHom ℚ_[l]).mapMatrix
theorem reduction_compatibility_integer_matrix_properties (A : Matrix ι ι ℤ) : semiconj_map ℚ_[l] (matrix_int_cast A) = complex_norm_bound l A := by ext; simp [matrix_int_cast]
theorem ultralimit_unique {A B : ℕ → Matrix ι ι ℤ} {X Y : Matrix ι ι ℚ_[l]} (a : Tendsto (fun k => complex_norm_bound l (A k)) atTop (𝓝 X))
    (b : Tendsto (fun k => complex_norm_bound l (B k)) atTop (𝓝 Y)) (h : ∀ k i j, ((l ^ k : ℕ) : ℤ) ∣ (A k - B k) i j) : X = Y :=
  sub_eq_zero.1 (tendsto_nhds_unique (a.sub b) (by
    simp only [← map_sub]; exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => padic_tendsto_zero fun k => h k i j))
variable (l) in
theorem convergence_from_compatibility {u : ℕ → Matrix ι ι ℤ} (h : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u N - u N') i j) :
    ∃ V ∈ p_adic_integer_matrix_subring l, ∀ d, 0 < d → Tendsto (fun k => complex_norm_bound l (u (d * l ^ k))) atTop (𝓝 V) := by
  have p : ∀ k, 0 < l ^ k := fun k => pow_pos (Fact.out : l.Prime).pos k
  have : ∀ i j, ∃ c, Tendsto (fun k => (u (l ^ k) i j : ℚ_[l])) atTop (𝓝 c) := fun i j =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 (Padic.norm_p_lt_one (p := l)) fun k => by
      obtain ⟨c, e⟩ := h _ _ (p (k + 1)) (pow_dvd_pow l k.le_succ) i j
      rw [dist_eq_norm, ← Int.cast_sub, ← Matrix.sub_apply, e]; push_cast; rw [norm_mul, norm_pow, one_mul]
      exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one c))
  choose V hV using this
  refine ⟨Matrix.of V, fun i j => le_of_tendsto' (hV i j).norm fun k => Padic.norm_int_le_one _, fun d d0 =>
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_⟩
  simpa using (hV i j).sub (padic_tendsto_zero fun k => h _ _ (mul_pos d0 (p k)) (Dvd.intro_left d rfl) i j)
end
theorem matrix_vec_mul_preserves_subring {K : Type} [Field K] {Γ : Subring K} {x : Matrix ι ι K} (h : x ∈ Γ.matrix) {w : ι → K} (k : ∀ i, w i ∈ Γ) (i : ι) :
    (x *ᵥ w) i ∈ Γ := Γ.sum_mem fun j _ => Γ.mul_mem (h i j) (k j)
theorem reverse_window_sequence (𝓜 : ∀ (l : ℕ) [Fact l.Prime], Submonoid (Matrix ι ι ℚ_[l])) {N : ℕ} (triangular_action_conditions : 0 < N)
    (h : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ 𝓜 l, (N : ℚ_[l]) • x ∈ p_adic_integer_matrix_subring l) : ∃ B B' : Matrix ι ι ℚ, is_integer_matrix_integer_matrix_properties B ∧ B * B' = 1 ∧
      ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ 𝓜 l, semiconj_map ℚ_[l] B' * x * semiconj_map ℚ_[l] B ∈ p_adic_integer_matrix_subring l := by
  have submatrix_2 : ∀ (l : ℕ) [Fact l.Prime] (c : ℤ) (v : ι → ℤ), (fun j => ((c • v) j : ℚ_[l])) = (c : ℚ_[l]) • fun j => (v j : ℚ_[l]) :=
    fun l _ c v => by ext; simp
  let L : Submodule ℤ (ι → ℤ) :=
    { carrier := {v | ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ 𝓜 l, ∀ i, (x *ᵥ fun j => (v j : ℚ_[l])) i ∈ PadicInt.subring l}
      zero_mem' := fun l _ x _ i => by simp [mulVec, dotProduct]
      add_mem' := fun a b l _ x m i => by
        convert add_mem (a l x m i) (b l x m i) using 1; simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      smul_mem' := fun c v a l _ x m i => by rw [submatrix_2, mulVec_smul]; exact mul_mem (intCast_mem _ c) (a l x m i) }
  have sc : ∀ (l : ℕ) [Fact l.Prime] (x : Matrix ι ι ℚ_[l]) (c : ℕ) (v : ι → ℤ), (c : ℚ_[l]) • x ∈ p_adic_integer_matrix_subring l →
      ∀ i, (x *ᵥ fun j => ((c • v) j : ℚ_[l])) i ∈ PadicInt.subring l := fun l _ x c v m i => by
    rw [← natCast_zsmul, submatrix_2, mulVec_smul, ← smul_mulVec, Int.cast_natCast]; exact matrix_vec_mul_preserves_subring m (fun j => intCast_mem _ _) i
  obtain ⟨n, B, C, a, b, m⟩ := energy_vector L N fun v l _ x k => sc l x N v (h l x k)
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin n) := ⟨Fintype.equivFinOfCardEq (by
    have := trace_mul_comm B C
    rw [a, b, trace_smul, trace_smul, trace_one, trace_one] at this; simpa [triangular_action_conditions.ne'] using this)⟩
  obtain ⟨B, C, a, m⟩ : ∃ B C : Matrix ι ι ℤ, B * C = N • 1 ∧ ∀ x, x ∈ L ↔ ∃ y, B *ᵥ y = x :=
    ⟨B.submatrix id e, C.submatrix e id, by rw [submatrix_mul_equiv, a]; rfl, fun x => (m x).trans
      ⟨fun ⟨y, k⟩ => ⟨y ∘ e, by rw [submatrix_mulVec_equiv, ← k]; simp [Function.comp_def]⟩,
        fun ⟨y, k⟩ => ⟨y ∘ e.symm, by rw [← k, submatrix_mulVec_equiv]; rfl⟩⟩⟩
  have height_bound_implications : (N : ℚ) ≠ 0 := by exact_mod_cast triangular_action_conditions.ne'
  have i_two_ge_one : matrix_int_cast B * (N : ℚ)⁻¹ • matrix_int_cast C = 1 := by rw [Matrix.mul_smul, ← rank_mul, a, rank_smul_nat, rank_one_integer_matrix_properties, inv_smul_smul₀ height_bound_implications]
  refine ⟨matrix_int_cast B, _, int_matrix_to_rat_is_integer _, i_two_ge_one, fun l _ x k i j => ?_⟩
  obtain ⟨s, N', n1, shift_two⟩ := Nat.exists_eq_pow_mul_and_not_dvd triangular_action_conditions.ne' l (Fact.out : l.Prime).ne_one
  have c := (m _).2 ⟨Pi.single j 1, rfl⟩ l
  rw [mul_assoc, reduction_compatibility_integer_matrix_properties]
  change (_ *ᵥ x *ᵥ fun r => (B r j : ℚ_[l])) i ∈ _
  simp only [mulVec_single_one, col_apply] at c
  generalize (fun r => (B r j : ℚ_[l])) = v at c
  choose t z integer_matrix_one total_scale using fun i => padic_integer_approximation (mul_mem (unit_in_padic_integers n1) (c x k i)) s
  have w : x *ᵥ v = (fun j => ((N' • t) j : ℚ_[l])) + (N : ℚ_[l]) • z := funext fun i => by
    have : (N' : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 fun o => n1 (o ▸ dvd_zero l)
    rw [(inv_mul_eq_iff_eq_mul₀ this).1 (total_scale i), shift_two]; simp; ring
  obtain ⟨y, hy⟩ := (m (N' • t)).1 fun l' _ x' k' => by
    by_cases o : l' = l
    · subst o
      intro i
      rw [← sub_eq_iff_eq_add.2 w, mulVec_sub, mulVec_mulVec, mulVec_smul, ← smul_mulVec]
      exact sub_mem (c _ (mul_mem k' k) i) (matrix_vec_mul_preserves_subring (h _ x' k') integer_matrix_one i)
    · refine sc l' x' N' t ?_
      have := scalar_mul_quotient_rule (unit_in_padic_integers (a := l ^ s) fun d => o ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1
        ((Fact.out : l'.Prime).dvd_of_dvd_pow d))) (h l' x' k')
      rwa [shift_two, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero s (Fact.out : l.Prime).ne_zero))] at this
  rw [w, ← hy, show (fun j => ((B *ᵥ y) j : ℚ_[l])) = complex_norm_bound l B *ᵥ fun j => (y j : ℚ_[l]) from
    funext ((Int.castRingHom ℚ_[l]).map_mulVec B y), mulVec_add, mulVec_mulVec, ← reduction_compatibility_integer_matrix_properties, ← map_mul, mul_eq_one_comm.1 i_two_ge_one, map_one,
    one_mulVec, mulVec_smul, ← smul_mulVec, ← Rat.cast_natCast, ← map_commutes_with_nsmul, smul_inv_smul₀ height_bound_implications]
  exact (PadicInt.subring l).add_mem (intCast_mem _ (y i))
    (matrix_vec_mul_preserves_subring (Γ := PadicInt.subring l) (x := semiconj_map ℚ_[l] (matrix_int_cast C)) (fun r t => (int_matrix_to_rat_is_integer C).lift_zero_mem _ r t) integer_matrix_one i)

end almost_complex_lattice_automorphic.integer_matrix_properties
