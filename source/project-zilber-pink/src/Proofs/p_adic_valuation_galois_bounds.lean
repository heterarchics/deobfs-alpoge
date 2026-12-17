import Proofs.matrix_entrywise_norm_bound
import Proofs.diophantine_valuation_cond
import Proofs.lie_torus_eigenvalue

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
section
variable {n l : ℕ} [hl : Fact l.Prime] {γ : sq_matrix n ℚ_[l]}
theorem one_satisfies_p_adic_valuation_galois_2 : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 (1 : sq_matrix n ℚ_[l]) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem matrix_entrywise_norm_bound_p_adic_valuation_galois_2.add {r : ℝ} {A B : sq_matrix n ℚ_[l]} (h : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r A) (h' : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r B) : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r (A + B) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem matrix_entrywise_norm_bound_p_adic_valuation_galois_2.int {r : ℝ} (h : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r (γ - 1)) (r1 : r ≤ 1) : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 γ := sub_add_cancel γ 1 ▸ matrix_entrywise_norm_bound_p_adic_valuation_galois_2.add (fun i j => (h i j).trans r1) one_satisfies_p_adic_valuation_galois_2
theorem matrix_entrywise_norm_bound_p_adic_valuation_galois_2.gamma_power_minus_one {r : ℝ} (h : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r (γ - 1)) (height_zero_real : 0 ≤ r) (r1 : r ≤ 1) (k : ℕ) : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r (γ ^ k - 1) := by
  induction k with
  | zero => exact fun i j => by simpa using height_zero_real
  | succ k ih =>
    rw [show γ ^ (k + 1) - 1 = γ * (γ ^ k - 1) + (γ - 1) by rw [pow_succ']; noncomm_ring]
    exact (one_mul r ▸ (h.int r1).mul ih one_pos.le height_zero_real).add h
theorem to_transfer_data {r : ℝ} (h : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r (γ - 1)) (height_zero_real : 0 ≤ r) (r1 : r ≤ 1) (m : ℕ) : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 (r * r) (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) ∧
    matrix_entrywise_norm_bound_p_adic_valuation_galois_2 (r * r) (∑ i ∈ Finset.range m, γ ^ i - (m : ℚ_[l]) • 1 - (m.choose 2 : ℚ_[l]) • (γ - 1)) := by
  induction m with
  | zero => exact ⟨fun i j => by simpa using mul_nonneg height_zero_real height_zero_real, fun i j => by simpa using mul_nonneg height_zero_real height_zero_real⟩
  | succ m ih =>
    constructor
    · rw [show γ ^ (m + 1) - 1 - ((m + 1 : ℕ) : ℚ_[l]) • (γ - 1) = (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) + (γ ^ m - 1) * (γ - 1) by
        rw [pow_succ, Nat.cast_succ, add_smul, one_smul, sub_mul, mul_sub, mul_one, one_mul]; abel]
      exact ih.1.add ((h.gamma_power_minus_one height_zero_real r1 m).mul h height_zero_real height_zero_real)
    · convert ih.2.add ih.1 using 1
      rw [Finset.sum_range_succ, Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.cast_succ, Nat.cast_add, add_smul, add_smul,
        one_smul]
      abel
theorem sum_gamma_powers_annihilator_trivial (h2 : 2 < l) (h : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ‖(l : ℚ_[l])‖ (γ - 1)) {m : ℕ} (hm : m.Prime) {v : vec_2 n ℚ_[l]}
    (e : (∑ i ∈ Finset.range m, γ ^ i) *ᵥ v = 0) : v = 0 := by
  have r1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have m0 : 0 < ‖(m : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hm.ne_zero)
  obtain ⟨a, b⟩ : ‖(l : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ ∧ ‖(m.choose 2 : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ := by
    by_cases c : m = l
    · subst c
      obtain ⟨k, hk⟩ := hm.dvd_choose_self two_ne_zero h2
      rw [hk, Nat.cast_mul, norm_mul]
      exact ⟨le_rfl, mul_le_of_le_one_right m0.le (IsUltrametricDist.norm_natCast_le_one _ k)⟩
    · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hl.out hm).2 (Ne.symm c))]
      exact ⟨r1.le, IsUltrametricDist.norm_natCast_le_one _ _⟩
  have := (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.add (r := ‖(m : ℚ_[l])‖ * ‖(l : ℚ_[l])‖) (fun i j => ((to_transfer_data h (norm_nonneg _) r1.le m).2 i j).trans
    (mul_le_mul_of_nonneg_right a (norm_nonneg _))) fun i j => (h.smul (m.choose 2 : ℚ_[l]) i j).trans
      (mul_le_mul_of_nonneg_right b (norm_nonneg _))).fin_enum_to_poly_ring (by positivity) v
  rw [sub_add_cancel, sub_mulVec, e, zero_sub, norm_neg, smul_mulVec, one_mulVec, norm_smul, mul_assoc,
    mul_le_mul_iff_right₀ m0] at this
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
theorem matrix_power_fixpoint (h2 : 2 < l) {m : ℕ} (h0 : 0 < m) : ∀ {γ : sq_matrix n ℚ_[l]}, matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ‖(l : ℚ_[l])‖ (γ - 1) → ∀ {v}, γ ^ m *ᵥ v = v → γ *ᵥ v = v := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact fun _ _ e => by rwa [pow_one] at e
  | prime_mul q m hq ih =>
    refine fun {γ} h v e => ih (Nat.pos_of_mul_pos_left h0) h (sub_eq_zero.1 (sum_gamma_powers_annihilator_trivial h2
      (h.gamma_power_minus_one (norm_nonneg _) Padic.norm_p_lt_one.le m) hq ?_))
    rw [show γ ^ m *ᵥ v - v = (γ ^ m - 1) *ᵥ v by rw [sub_mulVec, one_mulVec], mulVec_mulVec, geom_sum_mul, ← pow_mul, mul_comm m,
      sub_mulVec, e, one_mulVec, sub_self]
theorem norm_bound_via_real_span (U : nat_le_mul_class n) {a : vec_2 n ℚ_[l]} (h : a ∈ weighted_l1_ball ℚ_[l] U) : ∃ N : ℕ, 0 < N ∧ ∀ ε > 0, ∃ b : vec_2 n ℤ, cast_vec_int_to_rat b ∈ U ∧
    ‖(N : ℚ_[l]) • a - cast_vec_to_field ℚ_[l] (cast_vec_int_to_rat b)‖ ≤ ε := by
  have span_inclusion : ∀ (k : ℤ) (b : vec_2 n ℤ), cast_vec_int_to_rat (k • b) = (k : ℚ) • cast_vec_int_to_rat b ∧ cast_vec_to_field ℚ_[l] (cast_vec_int_to_rat (k • b)) = (k : ℚ_[l]) • cast_vec_to_field ℚ_[l] (cast_vec_int_to_rat b) := fun k b =>
    ⟨funext fun i => by simp [cast_vec_int_to_rat], funext fun i => by simp [cast_vec_int_to_rat, cast_vec_to_field]⟩
  have n1 : ∀ (c : ℚ_[l]) (v : vec_2 n ℚ_[l]) ε, ‖c‖ ≤ 1 → ‖v‖ ≤ ε → ‖c • v‖ ≤ ε := fun c v ε a b =>
    (norm_smul c v).trans_le ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨d, A, -, d0, e, -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_vectors x x
    refine ⟨d, d0, fun ε h => ⟨A, e ▸ U.smul_mem _ hx, (norm_eq_zero.2 (sub_eq_zero.2 (funext fun i => ?_))).trans_le h.le⟩⟩
    simp [e, cast_vec_to_field]
  | zero => exact ⟨1, one_pos, fun ε h => ⟨0, transfer_structure_congruence.embedding_zero_transfer_structure_congruence ▸ U.zero_mem, (norm_eq_zero.2 (funext fun i => by simp [cast_vec_to_field, cast_vec_int_to_rat])).trans_le h.le⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨N', a', b'⟩ := hy
    refine ⟨N * N', Nat.mul_pos a a', fun ε h => ?_⟩
    obtain ⟨z, c, d⟩ := b ε h
    obtain ⟨z', c', d'⟩ := b' ε h
    refine ⟨(N' : ℤ) • z + (N : ℤ) • z', ?_, le_of_eq_of_le (congrArg norm (funext fun i => ?_))
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (n1 N' _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d)
        (n1 N _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d')))⟩
    · convert U.add_mem (U.smul_mem N' c) (U.smul_mem N c') using 1
      exact funext fun i => by simp [cast_vec_int_to_rat]
    · simp [cast_vec_int_to_rat, cast_vec_to_field]
      ring
  | smul c x _ hx =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨m, hm⟩ := small l ‖c‖
    rw [← norm_mul] at hm
    refine ⟨l ^ m * N, Nat.mul_pos (pow_pos hl.out.pos m) a, fun ε h => ?_⟩
    obtain ⟨z, c', d⟩ := b ε h
    obtain ⟨k, hk⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, hm⟩ : ℤ_[l]) h
    refine ⟨k • z, (span_inclusion k z).1 ▸ U.smul_mem _ c', le_of_eq_of_le (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _
      ((((l ^ m : ℕ) : ℚ_[l]) * c - k) • cast_vec_to_field ℚ_[l] (cast_vec_int_to_rat z))).trans (max_le (n1 _ _ ε hm d) ((norm_smul _ _).trans_le
        ((mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg one_pos.le).2 fun i => ?_)).trans
          ((dist_eq_norm _ _).symm.trans_le hk.le)))))⟩
    · rw [(span_inclusion k z).2, Nat.cast_mul]
      module
    · simpa [cast_vec_to_field, cast_vec_int_to_rat] using IsUltrametricDist.norm_intCast_le_one ℚ_[l] (z i)
theorem divisibility_iff_padic_norm_bound {b : vec_2 n ℤ} {j : ℕ} : (∀ i, (l : ℤ) ^ j ∣ b i) ↔ ‖cast_vec_to_field ℚ_[l] (cast_vec_int_to_rat b)‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  rw [pi_norm_le_iff_of_nonneg (by positivity), Padic.norm_p, inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg]
  exact forall_congr' fun i => by simpa [cast_vec_to_field, cast_vec_int_to_rat] using (Padic.norm_int_le_pow_iff_dvd (b i) j).symm
theorem vanishing_by_norm_decay {v : vec_2 n ℚ_[l]} {r : ℝ} (h : ∀ j : ℕ, ‖v‖ ≤ r * ‖(l : ℚ_[l])‖ ^ j) : v = 0 := norm_le_zero_iff.1
  (ge_of_tendsto' (mul_zero r ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).const_mul r) h)
theorem ad_norm_bound_p_adic_valuation_galois_2 (Lt : structure_alt_jac n) (x : vec_2 n ℚ_[l]) : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ‖x‖ (ad Lt _ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (norm_le_pi_norm x k))
end
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F] {Lt : structure_alt_jac n}
theorem ring_hom_sub_one {R S : Type} [Ring R] [Ring S] (f : R →+* S) (x : R) : f x - 1 = f (x - 1) := by rw [map_sub, map_one]
theorem adjoin_map_compatibility (α : sq_matrix n ℚ) (x : vec_2 n ℚ) : α.map Rat.cast *ᵥ cast_vec_to_field F x = cast_vec_to_field F (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (Rat.castHom F) α x i).symm
theorem ad_of_coe_eq_map_coe (t : vec_2 n ℚ) : ad Lt F (cast_vec_to_field F t) = (ad Lt ℚ t).map Rat.cast := Matrix.ext fun i j => by
  simp [ad, cast_vec_to_field, Matrix.sum_apply]
theorem coe_injective_p_adic_valuation_galois_2 {x y : vec_2 n ℚ} (h : cast_vec_to_field F x = cast_vec_to_field F y) : x = y := funext fun i => Rat.cast_injective (congrFun h i)
theorem coe_zero_p_adic_valuation_galois_2 : cast_vec_to_field F (0 : vec_2 n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem coe_mem_span {U : nat_le_mul_class n} {x : vec_2 n ℚ} (h : x ∈ U) : cast_vec_to_field F x ∈ weighted_l1_ball F U := Submodule.subset_span ⟨x, h, rfl⟩
theorem linear_map_scalar_commute (φ : F →ₗ[ℚ] ℚ) (α : sq_matrix n ℚ) (y : vec_2 n F) : α *ᵥ (φ ∘ y) = φ ∘ (α.map Rat.cast *ᵥ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem submodule_span_extension {U : nat_le_mul_class n} {W : Submodule F (vec_2 n F)} (A : sq_matrix n F) (h : ∀ x ∈ U, A *ᵥ cast_vec_to_field F x ∈ W) : ∀ x ∈ weighted_l1_ball F U, A *ᵥ x ∈ W :=
  (Submodule.span_le (p := W.comap A.mulVecLin)).2 (by rintro _ ⟨x, a, rfl⟩; exact h x a)
theorem kernel_inclusion_adjoin {α β : sq_matrix n ℚ} (h : ∀ x, α *ᵥ x = 0 → β *ᵥ x = 0) {y : vec_2 n F} (e : α.map Rat.cast *ᵥ y = 0) :
    β.map Rat.cast *ᵥ y = 0 := submodule_span_extension (W := ⊥) (U := LinearMap.ker α.mulVecLin) _
  (fun x a => show _ = 0 by rw [adjoin_map_compatibility, h x a, coe_zero_p_adic_valuation_galois_2]) y (span_rational_characterization.2 fun φ => show α *ᵥ _ = 0 by
    rw [linear_map_scalar_commute, e]; exact funext fun _ => map_zero φ)
omit [CharZero F] in
theorem adjoin_element_preserves_invariant_subspace {A B : sq_matrix n F} {W : Submodule F (vec_2 n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (b : B ∈ Algebra.adjoin F {A}) :
    ∀ x ∈ W, B *ᵥ x ∈ W := by
  induction b using Algebra.adjoin_induction with
  | mem z hz => exact Set.mem_singleton_iff.1 hz ▸ h
  | algebraMap r => exact fun x a => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem r a
  | add x y _ _ hx hy => exact fun z a => add_mulVec x y z ▸ W.add_mem (hx z a) (hy z a)
  | mul x y _ _ hx hy => exact fun z a => mulVec_mulVec z x y ▸ hx _ (hy z a)
omit [CharZero F] in
theorem exists_power_fixing {A : sq_matrix n F} {v : vec_2 n F} (h : A *ᵥ v = v) (k : ℕ) : A ^ k *ᵥ v = v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
omit [CharZero F] in
theorem commuting_matrix_fixed_point_bound {A B : sq_matrix n F} (c : Commute A B) (h1 : ∀ k, 0 < k → ∀ v, B ^ k *ᵥ v = v → (B - 1) *ᵥ v = 0)
    (h2 : ∀ v, (B - 1) *ᵥ (B - 1) *ᵥ v = 0 → (B - 1) *ᵥ v = 0) :
    ∃ i ≤ n, ∀ k, 0 < k → ∀ v, (A * B ^ i) ^ k *ᵥ v = v → B *ᵥ v = v := by
  by_contra! h
  choose! k kappa_injective v v1 v2 using h
  obtain ⟨K, K0, hK⟩ : ∃ K, 0 < K ∧ ∀ i ≤ n, k i ∣ K := ⟨∏ i ∈ Finset.range (n + 1), k i,
    Finset.prod_pos fun i a => kappa_injective i (Finset.mem_range_succ_iff.1 a), fun i a => Finset.dvd_prod_of_mem _ (Finset.mem_range_succ_iff.2 a)⟩
  let T := fun i => (A * B ^ i) ^ K
  have c1 : ∀ i, Commute B (T i) := fun i => (c.symm.mul_right ((Commute.refl B).pow_right i)).pow_right K
  have c2 : ∀ i j, Commute (T i) (T j) := fun i j => ((((Commute.refl A).mul_right (c.pow_right j)).pow_right K).mul_left
    ((c1 j).pow_left i)).pow_left K
  have swap_flag : ∀ {X Y : sq_matrix n F}, Commute X Y → ∀ v, X *ᵥ Y *ᵥ v = Y *ᵥ X *ᵥ v := fun c v => by rw [mulVec_mulVec, c.eq, mulVec_mulVec]
  have abs_le_one_cases : ∀ i, Commute (B - 1) (T i) := fun i => (c1 i).sub_left (.one_left _)
  have key : ∀ (s : Finset (Fin (n + 1))) (w : Fin (n + 1) → vec_2 n F), (∀ i : Fin (n + 1), T i *ᵥ w i = w i ∨ i.1 ∉ s.image Fin.val) →
      ∑ i ∈ s, (B - 1) *ᵥ w i = 0 → ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun s => by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert j s lt ih =>
      intro w f z
      have f' : ∀ i ∈ insert j s, T i *ᵥ w i = w i := fun i a => (f i).resolve_right (not_not.2 (Finset.mem_image_of_mem _ a))
      have excluded_index : j ∉ s := fun a => (lt j a).false
      rw [Finset.sum_insert excluded_index] at z
      have t : ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun i a => by
        have := ih (fun i => T j *ᵥ w i - w i) (fun i => or_iff_not_imp_right.2 fun b => by
          obtain ⟨i', b, e⟩ := Finset.mem_image.1 (not_not.1 b)
          rw [mulVec_sub, swap_flag (c2 i j), f' i (Finset.mem_insert_of_mem (Fin.ext e ▸ b))]) (by
          simp only [mulVec_sub, swap_flag (abs_le_one_cases j), Finset.sum_sub_distrib, ← mulVec_sum, eq_neg_of_add_eq_zero_right z]
          rw [mulVec_neg, ← swap_flag (abs_le_one_cases j), f' j (Finset.mem_insert_self _ _), sub_self]) i a
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show i.1 < j.1 from lt i a)
        refine h2 _ (h1 ((d + 1) * K) (by positivity) _ ?_)
        rw [mulVec_sub, sub_eq_zero, show T j = B ^ ((d + 1) * K) * T i by
          rw [← (c1 i).pow_left _ |>.symm.eq, pow_mul, ← ((c.pow_right _).mul_left ((Commute.refl B).pow_pow _ _)).mul_pow,
            Matrix.mul_assoc, ← pow_add, ← add_assoc, ← hd], ← mulVec_mulVec, f' i (Finset.mem_insert_of_mem a)] at this
        rw [swap_flag (((Commute.refl B).sub_right (.one_right B)).pow_left _), this]
      rw [Finset.sum_eq_zero t, add_zero] at z
      exact Finset.forall_mem_insert _ _ _ |>.2 ⟨z, t⟩
  have li : LinearIndependent F fun i : Fin (n + 1) => (B - 1) *ᵥ v i := linearIndependent_iff'.2 fun s g z i a => by
    have := key s (fun i => g i • v i) (fun i => .inl (by
      obtain ⟨r, hr⟩ := hK i i.is_le
      simp only [T]
      rw [mulVec_smul, hr, pow_mul, exists_power_fixing (v1 i i.is_le)])) (by simpa only [mulVec_smul] using z) i a
    rw [mulVec_smul, sub_mulVec, one_mulVec] at this
    exact (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (v2 i i.is_le))
  simpa using li.fintype_card_le_finrank
end
section
variable {p n : ℕ} [hp : Fact p.Prime] {u : ℕ → sq_matrix n ℤ} {γ : sq_matrix n (contraction_like_map p)}
omit hp in
theorem matrix_vec_mul_componentwise (q : primes_neq_p p) (a : sq_matrix n (contraction_like_map p)) (v : vec_2 n (contraction_like_map p)) : (fun i => (a *ᵥ v) i q) = ev_injective_second q a *ᵥ fun i => v i q :=
  funext (RingHom.map_mulVec (Pi.evalRingHom (fun q : primes_neq_p p => ℚ_[q.1.1]) q) a v)
omit hp in
theorem matrix_eq_iff_componentwise {a : sq_matrix n (contraction_like_map p)} {x y : vec_2 n ℚ} : a *ᵥ combined_param p x = combined_param p y ↔ ∀ q, ev_injective_second q a *ᵥ cast_vec_to_field _ x = cast_vec_to_field _ y :=
  ⟨fun h q => (matrix_vec_mul_componentwise q a _).symm.trans (by rw [h]), fun h => funext fun i => funext fun q =>
    (congrFun (matrix_vec_mul_componentwise q a (combined_param p x)) i).trans (congrFun (h q) i)⟩
theorem approximation_error_bound_p_adic_valuation_galois_2 (lie_subalgebra_from_embedding : structure_good_function u γ) (q : primes_neq_p p) (j : ℕ) (a : vec_2 n ℤ) :
    ‖cast_vec_to_field ℚ_[q.1.1] (cast_vec_int_to_rat (u (q.1.1 ^ j) *ᵥ a)) - ev_injective_second q γ *ᵥ cast_vec_to_field _ (cast_vec_int_to_rat a)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := by
  have := (matrix_eval_iff_entrywise_bound.1 (equiv_iff_valuation.1 (lie_subalgebra_from_embedding _ (pow_pos q.1.2.pos j) (K.distance_bound_for_approximants_probabilistic_independence_bounds hp.out q j)) q)).fin_enum_to_poly_ring (norm_nonneg _) (cast_vec_to_field _ (cast_vec_int_to_rat a))
  rw [map_sub, sub_mulVec, Nat.cast_pow, norm_pow] at this
  rw [transfer_structure_congruence.embedding_mul_vec, ← adjoin_map_compatibility]
  exact this.trans (mul_le_of_le_one_right (by positivity) (by simpa using (divisibility_iff_padic_norm_bound (l := q.1.1) (b := a) (j := 0)).1 (by simp)))
omit hp in
theorem cast_int_subtraction_linearity {F : Type} [Field F] [CharZero F] (a b : vec_2 n ℤ) : cast_vec_to_field F (cast_vec_int_to_rat (a - b)) = cast_vec_to_field F (cast_vec_int_to_rat a) - cast_vec_to_field F (cast_vec_int_to_rat b) :=
  funext fun i => by simp [cast_vec_to_field, cast_vec_int_to_rat]
theorem galois_action_preserves_subspace {U : nat_le_mul_class n} (c : perm_agreeing_below u U U) (lie_subalgebra_from_embedding : structure_good_function u γ) (q : primes_neq_p p) : ∀ x ∈ weighted_l1_ball _ U, ev_injective_second q γ *ᵥ x ∈ weighted_l1_ball _ U :=
  submodule_span_extension _ fun x hx => by
    obtain ⟨d, A, -, d0, e, -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_vectors x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ_[q.1.1]) ≠ 0), ← mulVec_smul,
      show (d : ℚ_[q.1.1]) • cast_vec_to_field _ x = cast_vec_to_field _ (cast_vec_int_to_rat A) from funext fun i => by simp [e, cast_vec_to_field]]
    refine (weighted_l1_ball ℚ_[q.1.1] U).closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε h => ?_)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := c _ (pow_pos q.1.2.pos j) A (e ▸ U.smul_mem _ hx)
    have := divisibility_iff_padic_norm_bound.1 fun i => Nat.cast_pow (α := ℤ) q.1.1 j ▸ k_leq_R_bound i
    rw [cast_int_subtraction_linearity, ← dist_eq_norm] at this
    exact ⟨_, coe_mem_span bound_iterated, ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le
      ((dist_eq_norm' _ _).trans_le (approximation_error_bound_p_adic_valuation_galois_2 lie_subalgebra_from_embedding q j A)) this)).trans_lt hj⟩
theorem congruent_mod_integer_matrix_subring (lie_subalgebra_from_embedding : structure_good_function u γ) (q : primes_neq_p p) (h : congruent_mod_n q.1.1 (u q.1.1) 1) : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ‖(q.1.1 : ℚ_[q.1.1])‖ (ev_injective_second q γ - 1) := by
  choose k hk using h
  have := (equiv_iff_valuation.1 (lie_subalgebra_from_embedding _ q.1.2.pos (pow_one q.1.1 ▸ K.distance_bound_for_approximants_probabilistic_independence_bounds hp.out q 1)) q).symm.trans (equiv_iff_valuation.1 (equiv_of_eqv hp.out (β := 1)
    ⟨0, .of k, Matrix.ext fun i j => by
      simpa [frobenius_lift_framework.map_int_to_rat, Matrix.one_apply] using congrArg (Int.cast : ℤ → ℚ) (hk i j)⟩) q)
  rwa [matrix_eval_iff_entrywise_bound, map_preserves_one_p_adic_valuation_galois_2, map_sub, map_one] at this
end
theorem ad_ker_pairing_zero {D : data_bundle_almost_complex_lattice_automorphic} {p : ℕ} [Fact p.Prime] {u γ t} (q : primes_neq_p p) (lie_subalgebra_from_embedding : structure_good_function u γ) (t_is_divisible_by_p : uniform_diophantine_structural_data.structure_morphism (D := D) q.1.1 u t) {a b}
    (a1 : ad D.L _ (cast_vec_to_field _ (cast_vec_int_to_rat t)) *ᵥ a = 0) (bound_iterated : ad D.L _ (cast_vec_to_field _ (cast_vec_int_to_rat t)) *ᵥ b = 0) (a2 : ev_injective_second q γ *ᵥ a = a) (k_leq_R_bound : ev_injective_second q γ *ᵥ b = b) :
    ad D.L _ a *ᵥ b = 0 := by
  obtain ⟨m, t_is_divisible_by_p⟩ := t_is_divisible_by_p
  have az : ∀ x : vec_2 D.n ℤ, transfer_structure_congruence.map_int_to_rat (ad D.L ℤ x) = ad D.L ℚ (cast_vec_int_to_rat x) := fun x => Matrix.ext fun i j => by
    simp [ad, cast_vec_int_to_rat, Matrix.sum_apply, -zsmul_eq_mul]
  have height_zero_real : 0 < ‖(q.1.1 : ℚ_[q.1.1])‖ := K.norm_self_positive q q.1.2.pos
  have k : ∀ {a}, ad D.L _ (cast_vec_to_field _ (cast_vec_int_to_rat t)) *ᵥ a = 0 → ev_injective_second q γ *ᵥ a = a → ∃ N : ℚ_[q.1.1], N ≠ 0 ∧ ∀ j : ℕ, ∃ x, ad D.L ℤ t *ᵥ x = 0 ∧
      (∀ i, (q.1.1 : ℤ) ^ j ∣ (u (q.1.1 ^ j) *ᵥ x - x) i) ∧ ‖N • a - cast_vec_to_field _ (cast_vec_int_to_rat x)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := fun {a} a1 a2 => by
    obtain ⟨N, triangular_action_conditions, h⟩ := norm_bound_via_real_span (LinearMap.ker (ad D.L ℚ (cast_vec_int_to_rat t)).mulVecLin) (a := a) (span_rational_characterization.2 fun φ => by
      rw [LinearMap.mem_ker, mulVecLin_apply, linear_map_scalar_commute, ← ad_of_coe_eq_map_coe, a1]; exact funext fun _ => map_zero φ)
    refine ⟨N, Nat.cast_ne_zero.2 triangular_action_conditions.ne', fun j => (h _ (pow_pos height_zero_real j)).imp fun x h => ⟨transfer_structure_congruence.embedding_injective_transfer_structure_congruence (by
      rw [transfer_structure_congruence.embedding_mul_vec, az, transfer_structure_congruence.embedding_zero_transfer_structure_congruence]; exact h.1), divisibility_iff_padic_norm_bound.2 ?_, h.2⟩⟩
    have := ((matrix_eval_iff_entrywise_bound.1 (lie_subalgebra_from_embedding.int (q := q))).fin_enum_to_poly_ring one_pos.le _).trans ((one_mul _).trans_le h.2)
    rw [mulVec_sub, mulVec_smul, a2] at this
    rw [cast_int_subtraction_linearity, ← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm _ _).trans_le (approximation_error_bound_p_adic_valuation_galois_2 lie_subalgebra_from_embedding q j x))
      ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm' _ _).trans_le this) ((dist_eq_norm _ _).trans_le h.2))))
  obtain ⟨N, triangular_action_conditions, ha⟩ := k a1 a2
  obtain ⟨N', height_bound_implications, hb⟩ := k bound_iterated k_leq_R_bound
  refine (smul_eq_zero_iff_right (mul_ne_zero triangular_action_conditions height_bound_implications)).1 (vanishing_by_norm_decay (r := ‖N' • b‖ + 2) fun j => ?_)
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := ha (j + m)
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := hb (j + m)
  have le := pow_le_pow_of_le_one height_zero_real.le (nat_le_pow_T q _) (Nat.le_add_right j m)
  have h1 := divisibility_iff_padic_norm_bound.1 (t_is_divisible_by_p x y j x1 one_le_y_x fun i => ⟨c0_prime_bound i, y2 i⟩)
  rw [transfer_structure_congruence.embedding_mul_vec, az, ← adjoin_map_compatibility, ← ad_of_coe_eq_map_coe] at h1
  have h2 := ((ad_norm_bound_p_adic_valuation_galois_2 D.L _).fin_enum_to_poly_ring (norm_nonneg _) (N' • b)).trans (mul_le_mul_of_nonneg_right (n0_times_c0_cubed_bound.trans le) (norm_nonneg _))
  have h3 := ((ad_norm_bound_p_adic_valuation_galois_2 D.L (cast_vec_to_field _ (cast_vec_int_to_rat x))).fin_enum_to_poly_ring (norm_nonneg _) _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (by simpa using (divisibility_iff_padic_norm_bound (l := q.1.1) (b := x) (j := 0)).1 (by simp))).trans (h_zero_set_cover.trans le))
  refine (le_of_eq_of_le (congrArg norm ?_) norm_add₃_le).trans ((add_le_add_three h2 h3 h1).trans_eq (by ring))
  rw [ad_subtractive_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds, sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul _ N', smul_smul]
  abel
theorem composite_four_hypothesis_conclusion (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (mk_indexed_function : ring_homomorphism_properties) : closure_under_operation_property_p_adic_valuation_galois_2 := by
  intro D C σ y u U m a
  obtain ⟨u', w, -⟩ := (transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class C) σ y y u m).1
  have o := strong_implies_weak_condition a
  obtain ⟨V, l, t, e⟩ := (field_descent_valuation_3 D U y).1 o
  have q : real_span_lie V ⊓ D.pp y = real_span_lie U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (real_span_mono.2 l)) (by
    rw [finrank_meet_eq_double_dim o, finrank_meet_eq_double_dim t.1]; exact Nat.mul_le_mul_left 2 ((galois_gl_finite_fiber_3 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : nat_le_mul_class D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ int_to_rat_coe z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := orthogonal_complement_projection V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (nondegenerate_on_span t.1 _ (coe_mem_real_span a) (rational_orthogonality_lifts_to_real k)) j)) z
    have c := sub_mem k (l bound_iterated)
    exact Submodule.mem_sup.2 ⟨b, bound_iterated, z - b, ⟨c, (h _).2 (nondegenerate_on_span t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [ad_skew_orthogonality, rational_orthogonality_lifts_to_real k_leq_R_bound _ (ad_real_span_closure t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (perm_agreeing_below u) s s).mpr ((transfer_structure_congruence.k D u u' w _ _ (unit_l_adic_element D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => mk_indexed_function D _ σ y u m a ((h _).1 k.2) N i p⟩).2


end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
