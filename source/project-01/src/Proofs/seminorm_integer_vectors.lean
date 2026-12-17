module
public import Proofs.derivation_approximation_main

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.seminorm_lattice
open Matrix

theorem positive_definite_seminorm_lower_bound {r : ℕ} (N : Seminorm ℝ (Fin r → ℝ)) (hN : ∀ x, N x = 0 → x = 0) :
    ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x := by
  classical
  have valuation_compat_3 : 0 ≤ ∑ i, N (Pi.single i 1) := Finset.sum_nonneg fun i _ => apply_nonneg N _
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ x, N x ≤ (∑ i, N (Pi.single i 1)) * ‖x‖ := by
    intro x
    have hx : x = ∑ i, x i • (Pi.single i 1 : Fin r → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc N x = N (∑ i, x i • (Pi.single i 1 : Fin r → ℝ)) := by rw [← hx]
      _ ≤ ∑ i, N (x i • (Pi.single i 1 : Fin r → ℝ)) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
      _ = ∑ i, |x i| * N (Pi.single i 1) := by simp [map_smul_eq_mul, Real.norm_eq_abs]
      _ ≤ ∑ i, ‖x‖ * N (Pi.single i 1) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) (apply_nonneg N _)
      _ = (∑ i, N (Pi.single i 1)) * ‖x‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcont : Continuous N := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨_, valuation_compat_3⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_sub_map_le_sub N x y).trans (homogeneous_poly_norm_bound_variety_ideal_tools _)
  have h_sphere_subset : ∀ x : Fin r → ℝ, x ≠ 0 → ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin r → ℝ) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 hx).ne']
  by_cases kernel_nonzero : (Metric.sphere (0 : Fin r → ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, exists_orthogonal_nilpotent_element⟩ := (isCompact_sphere (0 : Fin r → ℝ) 1).exists_isMinOn kernel_nonzero hcont.continuousOn
    have h_x0_ne_zero : x₀ ≠ 0 := by
      rintro rfl
      rw [mem_sphere_zero_iff_norm, norm_zero] at hx₀
      exact zero_ne_one hx₀
    refine ⟨N x₀, lt_of_le_of_ne (apply_nonneg N _) fun h => h_x0_ne_zero (hN _ h.symm), fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 := isMinOn_iff.1 exists_orthogonal_nilpotent_element _ (h_sphere_subset x hx)
      rw [map_smul_eq_mul, norm_inv, norm_norm] at h1
      calc N x₀ * ‖x‖ ≤ ‖x‖⁻¹ * N x * ‖x‖ := mul_le_mul_of_nonneg_right h1 hxn.le
        _ = N x := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact absurd ⟨_, h_sphere_subset x hx⟩ kernel_nonzero

theorem minimal_integer_vector_exists {r : ℕ} (N : Seminorm ℝ (Fin r → ℝ)) (hN : ∀ x, N x = 0 → x = 0) (u₀ : Fin r → ℤ)
    (h_u0_le_u : u₀ ≠ 0) : ∃ v : Fin r → ℤ, v ≠ 0 ∧
      ∀ u : Fin r → ℤ, u ≠ 0 → N (fun a => (v a : ℝ)) ≤ N (fun a => (u a : ℝ)) := by
  obtain ⟨c, hc, ideal_restriction_norm_bound⟩ := positive_definite_seminorm_lower_bound N hN
  set B := N (fun a => (u₀ a : ℝ)) with hB
  have hS : {u : Fin r → ℤ | u ≠ 0 ∧ N (fun a => (u a : ℝ)) ≤ B}.Finite := by
    refine (Set.finite_Icc (fun _ => -⌈B / c⌉) (fun _ => ⌈B / c⌉)).subset fun u hu => ?_
    have hle : ‖(fun a => (u a : ℝ))‖ ≤ B / c := by
      rw [le_div_iff₀ hc, mul_comm]; exact (ideal_restriction_norm_bound _).trans hu.2
    have hb : ∀ a, |u a| ≤ ⌈B / c⌉ := fun a => by
      have h0 : |(u a : ℝ)| ≤ ‖(fun a => (u a : ℝ))‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun a => (u a : ℝ)) a
      have h1 : |(u a : ℝ)| ≤ B / c := h0.trans hle
      have h2 : ((|u a| : ℤ) : ℝ) ≤ ⌈B / c⌉ := by push_cast; exact h1.trans (Int.le_ceil _)
      exact_mod_cast h2
    exact Set.mem_Icc.2 ⟨Pi.le_def.2 fun a => neg_le_of_abs_le (hb a), Pi.le_def.2 fun a => le_of_abs_le (hb a)⟩
  obtain ⟨v, h_mem_set_4, ratio_le_sum_cross⟩ := Set.exists_min_image _ (fun u : Fin r → ℤ => N (fun a => (u a : ℝ))) hS
    ⟨u₀, h_u0_le_u, le_rfl⟩
  refine ⟨v, h_mem_set_4.1, fun u hu => ?_⟩
  by_cases h_subset_8 : N (fun a => (u a : ℝ)) ≤ B
  · exact ratio_le_sum_cross u ⟨hu, h_subset_8⟩
  · exact h_mem_set_4.2.trans (not_le.1 h_subset_8).le

theorem integer_vector_matrix_factorization {r : ℕ} (v : Fin (r + 1) → ℤ) (ratio_le_sum_cross : v ≠ 0) :
    ∃ (U V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) (d : ℤ), U * V = 1 ∧ ∀ a, v a = d * U a 0 := by
  classical
  obtain ⟨n, S⟩ := Submodule.smithNormalForm (Pi.basisFun ℤ (Fin (r + 1))) (Submodule.span ℤ {v})
  have h_mem_span_singleton : v ∈ Submodule.span ℤ {v} := Submodule.mem_span_singleton_self v
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have h1 := S.bN.sum_repr ⟨v, h_mem_span_singleton⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact absurd (by simpa using (congrArg Subtype.val h1).symm) ratio_le_sum_cross
    · exact h
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 (S.bN ⟨0, hn⟩).2
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact S.bN.ne_zero ⟨0, hn⟩ (Subtype.ext (by simpa using hm.symm))
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ j, j ≠ S.f ⟨0, hn⟩ → S.bM.repr v j = 0 := by
    intro j hj
    have h1 : m * S.bM.repr v j = S.a ⟨0, hn⟩ * (Finsupp.single (S.f ⟨0, hn⟩) (1 : ℤ)) j := by
      have h2 := congrArg (fun x => S.bM.repr x j) (hm.trans (S.snf ⟨0, hn⟩))
      simp only [map_smul, Finsupp.smul_apply, S.bM.repr_self, smul_eq_mul] at h2
      exact h2
    simp only [Finsupp.single_apply, Ne.symm hj, ↓reduceIte, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hm0
  have h_val_lt_one_4 : v = S.bM.repr v (S.f ⟨0, hn⟩) • S.bM (S.f ⟨0, hn⟩) := by
    conv_lhs => rw [← S.bM.sum_repr v]
    exact Finset.sum_eq_single _ (fun j _ hj => by rw [house_zero_eq_zero_house_function_and_theta_polynomials j hj, zero_smul]) (by simp)
  refine ⟨Matrix.of fun a j => S.bM (Equiv.swap 0 (S.f ⟨0, hn⟩) j) a,
    Matrix.of fun j a => S.bM.repr (Pi.single a 1) (Equiv.swap 0 (S.f ⟨0, hn⟩) j),
    S.bM.repr v (S.f ⟨0, hn⟩), ?_, fun a => ?_⟩
  · ext a a'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [Equiv.sum_comp (Equiv.swap 0 (S.f ⟨0, hn⟩))
      (fun j => S.bM j a * S.bM.repr (Pi.single a' 1) j)]
    have h1 := congrFun (S.bM.sum_repr (Pi.single a' (1 : ℤ))) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [show (if a = a' then (1 : ℤ) else 0) = (Pi.single a' (1 : ℤ) : Fin (r + 1) → ℤ) a by simp [Pi.single_apply], ← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [Matrix.of_apply, Equiv.swap_apply_left]
    calc v a = (S.bM.repr v (S.f ⟨0, hn⟩) • S.bM (S.f ⟨0, hn⟩)) a := congrFun h_val_lt_one_4 a
      _ = _ := by simp

theorem seminorm_bounded_integer_matrix {r : ℕ} (N : Seminorm ℝ (Fin r → ℝ)) (B : ℝ) (U V : Matrix (Fin r) (Fin r) ℤ)
    (hUV : U * V = 1) (e : Fin r → Fin r → ℤ) (he : (Matrix.of e).det ≠ 0)
    (hN : ∀ b, N (U.map (Int.castRingHom ℝ) *ᵥ fun a => (e b a : ℝ)) ≤ B) :
    ∃ e' : Fin r → Fin r → ℤ, (Matrix.of e').det ≠ 0 ∧ ∀ b, N (fun a => (e' b a : ℝ)) ≤ B := by
  refine ⟨fun b => U *ᵥ e b, ?_, fun b => ?_⟩
  · have h1 : Matrix.of (fun b => U *ᵥ e b) = Matrix.of e * U.transpose := by
      ext b a
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm]
    have hU : U.det ≠ 0 := fun h => by
      have h2 := congrArg Matrix.det hUV
      rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h2
      exact zero_ne_one h2
    rw [h1, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero he hU
  · have h1 : (fun a => ((U *ᵥ e b) a : ℝ)) = U.map (Int.castRingHom ℝ) *ᵥ fun a => (e b a : ℝ) := by
      funext a
      simpa [Function.comp_def] using RingHom.map_mulVec (Int.castRingHom ℝ) U (e b) a
    rw [h1]
    exact hN b

theorem seminorm_cons_bounded_below {n : ℕ} (N : Seminorm ℝ (Fin (n + 1) → ℝ)) (z : Fin n → ℝ) :
    BddBelow (Set.range fun t : ℝ => N (Fin.cons t z)) :=
  ⟨0, Set.forall_mem_range.2 fun _ => apply_nonneg N _⟩

theorem fin_cons_smul_compat {n : ℕ} (a s : ℝ) (z : Fin n → ℝ) :
    (Fin.cons (a * s) (a • z) : Fin (n + 1) → ℝ) = a • Fin.cons s z := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem fin_cons_add_compat {n : ℕ} (t s : ℝ) (z w : Fin n → ℝ) :
    (Fin.cons (t + s) (z + w) : Fin (n + 1) → ℝ) = Fin.cons t z + Fin.cons s w := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem fin_cons_zero_is_zero {n : ℕ} : (Fin.cons 0 0 : Fin (n + 1) → ℝ) = 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

def seminorm_quotient_by_first_coord {n : ℕ} (N : Seminorm ℝ (Fin (n + 1) → ℝ)) : Seminorm ℝ (Fin n → ℝ) :=
  Seminorm.ofSMulLE (fun z => ⨅ t : ℝ, N (Fin.cons t z))
    (le_antisymm ((ciInf_le (seminorm_cons_bounded_below N 0) 0).trans_eq (by rw [fin_cons_zero_is_zero, map_zero]))
      (le_ciInf fun _ => apply_nonneg N _))
    (fun z w => by
      have h1 : ∀ t s : ℝ, ⨅ u : ℝ, N (Fin.cons u (z + w)) ≤ N (Fin.cons t z) + N (Fin.cons s w) := fun t s =>
        (ciInf_le (seminorm_cons_bounded_below N _) (t + s)).trans (by rw [fin_cons_add_compat]; exact map_add_le_add N _ _)
      have h2 : ∀ s : ℝ, (⨅ u : ℝ, N (Fin.cons u (z + w))) - N (Fin.cons s w) ≤ ⨅ t : ℝ, N (Fin.cons t z) :=
        fun s => le_ciInf fun t => by linarith [h1 t s]
      have h3 : (⨅ u : ℝ, N (Fin.cons u (z + w))) - ⨅ t : ℝ, N (Fin.cons t z) ≤ ⨅ s : ℝ, N (Fin.cons s w) :=
        le_ciInf fun s => by linarith [h2 s]
      linarith)
    (fun a z => by
      have h1 : ∀ s : ℝ, (⨅ t : ℝ, N (Fin.cons t (a • z))) ≤ ‖a‖ * N (Fin.cons s z) := fun s =>
        (ciInf_le (seminorm_cons_bounded_below N _) (a * s)).trans_eq (by rw [fin_cons_smul_compat, map_smul_eq_mul])
      rcases eq_or_ne a 0 with rfl | ha
      · simpa using h1 0
      · have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
        rw [← div_le_iff₀' ha']
        exact le_ciInf fun s => by rw [div_le_iff₀' ha']; exact h1 s)

theorem seminorm_quotient_eval {n : ℕ} (N : Seminorm ℝ (Fin (n + 1) → ℝ)) (z : Fin n → ℝ) :
    seminorm_quotient_by_first_coord N z = ⨅ t : ℝ, N (Fin.cons t z) := rfl

def bounded_det_property (r : ℕ) : Prop := ∀ (N : Seminorm ℝ (Fin r → ℝ)) (ε : ℝ), 0 < ε → (∀ x, N x = 0 → x = 0) →
  (∀ θ : Fin r → ℤ, θ ≠ 0 → ∃ x, N x ≤ 1 ∧ ε ≤ |∑ a, θ a * x a|) →
  ∃ e : Fin r → Fin r → ℤ, (Matrix.of e).det ≠ 0 ∧ ∀ b, N (fun a => e b a) ≤ 3 ^ r / ε

theorem bounded_det_inductive_step {n : ℕ} (ih : bounded_det_property n) (N : Seminorm ℝ (Fin (n + 1) → ℝ)) (ε : ℝ)
    (hε : 0 < ε) (hN : ∀ x, N x = 0 → x = 0)
    (h : ∀ θ : Fin (n + 1) → ℤ, θ ≠ 0 → ∃ x, N x ≤ 1 ∧ ε ≤ |∑ a, θ a * x a|)
    (exists_orthogonal_nilpotent_element : ∀ u : Fin (n + 1) → ℤ, u ≠ 0 → N (Pi.single 0 1) ≤ N (fun a => (u a : ℝ))) :
    ∃ e : Fin (n + 1) → Fin (n + 1) → ℤ, (Matrix.of e).det ≠ 0 ∧
      ∀ b, N (fun a => e b a) ≤ 3 ^ (n + 1) / ε := by
  classical
  obtain ⟨c, hc, ideal_restriction_norm_bound⟩ := positive_definite_seminorm_lower_bound N hN
  have hcons : ∀ (t : ℝ) (z : Fin n → ℝ), ‖z‖ ≤ ‖(Fin.cons t z : Fin (n + 1) → ℝ)‖ := fun t z =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      simpa using norm_le_pi_norm (Fin.cons t z : Fin (n + 1) → ℝ) i.succ
  have nat_between_bounds : ∀ z, seminorm_quotient_by_first_coord N z = 0 → z = 0 := fun z hz => by
    have h1 : c * ‖z‖ ≤ seminorm_quotient_by_first_coord N z := by
      rw [seminorm_quotient_eval]
      exact le_ciInf fun t => (mul_le_mul_of_nonneg_left (hcons t z) hc.le).trans (ideal_restriction_norm_bound _)
    rw [hz] at h1
    have h2 : ‖z‖ ≤ 0 := by nlinarith [norm_nonneg z]
    exact norm_le_zero_iff.1 h2
  have h_matrix_identity_2 : ∀ θ : Fin n → ℤ, θ ≠ 0 → ∃ z, seminorm_quotient_by_first_coord N z ≤ 1 ∧ ε ≤ |∑ a, θ a * z a| := by
    intro θ hθ
    obtain ⟨x, hx1, h_remainder_9⟩ := h (Fin.cons 0 θ : Fin (n + 1) → ℤ)
      (fun h0 => hθ (funext fun a => by simpa using congrFun h0 a.succ))
    refine ⟨Fin.tail x, ?_, ?_⟩
    · calc seminorm_quotient_by_first_coord N (Fin.tail x) ≤ N (Fin.cons (x 0) (Fin.tail x)) := by
            rw [seminorm_quotient_eval]; exact ciInf_le (seminorm_cons_bounded_below N _) _
        _ = N x := by rw [Fin.cons_self_tail]
        _ ≤ 1 := hx1
    · simpa [Fin.sum_univ_succ, Fin.tail] using h_remainder_9
  obtain ⟨e', h_e_prime_prop, coroot_commutes_with_other_e⟩ := ih (seminorm_quotient_by_first_coord N) ε hε nat_between_bounds h_matrix_identity_2
  have hδ : 0 < 3 ^ n / (2 * ε) := by positivity
  have hlift : ∀ b, ∃ t : ℝ, N (Fin.cons t fun a => (e' b a : ℝ)) <
      seminorm_quotient_by_first_coord N (fun a => (e' b a : ℝ)) + 3 ^ n / (2 * ε) := fun b => by
    rw [seminorm_quotient_eval]
    exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hδ)
  choose t ht using hlift
  let y : Fin n → Fin (n + 1) → ℤ := fun b => (Fin.cons (round (t b)) (e' b) : Fin (n + 1) → ℤ)
  have hyR : ∀ b, (fun a => (y b a : ℝ)) =
      (Fin.cons (t b) fun a => (e' b a : ℝ)) + ((round (t b) : ℝ) - t b) • Pi.single 0 1 := by
    intro b
    ext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [y]
    · simp [y, Fin.succ_ne_zero]
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    apply h_e_prime_prop
    refine Matrix.det_eq_zero_of_row_eq_zero b fun a => ?_
    simpa [y] using congrFun hb a.succ
  have h_place_attained : ∀ b, N (fun a => (y b a : ℝ)) ≤
      seminorm_quotient_by_first_coord N (fun a => (e' b a : ℝ)) + 3 ^ n / (2 * ε) + N (Pi.single 0 1) / 2 := by
    intro b
    rw [hyR b]
    refine (map_add_le_add N _ _).trans ?_
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    have h1 : |(round (t b) : ℝ) - t b| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
    have h2 := mul_le_mul_of_nonneg_right h1 (apply_nonneg N (Pi.single 0 1))
    linarith [ht b]
  have h_arith_eq : 2 * (3 ^ n / ε) + 2 * (3 ^ n / (2 * ε)) = (3 : ℝ) ^ (n + 1) / ε := by
    field_simp; ring
  have hyb : ∀ b, N (fun a => (y b a : ℝ)) ≤ 3 ^ (n + 1) / ε := by
    intro b
    have h1 := exists_orthogonal_nilpotent_element (y b) (hy0 b)
    have h2 := h_place_attained b
    have h3 := coroot_commutes_with_other_e b
    linarith
  have he0 : N (Pi.single 0 1) ≤ 3 ^ (n + 1) / ε := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      obtain ⟨x, hx1, h_remainder_9⟩ := h (Pi.single 0 1) (fun h0 => by simpa using congrFun h0 0)
      have hx : x = x 0 • (Pi.single 0 1 : Fin (0 + 1) → ℝ) := by
        ext a
        rw [Fin.fin_one_eq_zero a]
        simp
      have h1 : N x = |x 0| * N (Pi.single 0 1) := by
        conv_lhs => rw [hx]
        rw [map_smul_eq_mul, Real.norm_eq_abs]
      have h2 : ε ≤ |x 0| := by simpa using h_remainder_9
      have h3 := mul_le_mul_of_nonneg_right h2 (apply_nonneg N (Pi.single 0 1))
      rw [le_div_iff₀ hε]
      norm_num
      linarith
    · exact (exists_orthogonal_nilpotent_element _ (hy0 ⟨0, hn⟩)).trans (hyb _)
  have hcast : (fun a => (((Pi.single (0 : Fin (n + 1)) (1 : ℤ) : Fin (n + 1) → ℤ) a : ℤ) : ℝ)) = Pi.single 0 1 := by
    ext a
    by_cases ha : a = 0 <;> simp [ha]
  refine ⟨Fin.cons (Pi.single 0 1) y, ?_, fun b => ?_⟩
  · have hsub : (Matrix.of (Fin.cons (Pi.single 0 1) y : Fin (n + 1) → Fin (n + 1) → ℤ)).submatrix Fin.succ
        (Fin.succAbove 0) = Matrix.of e' := by
      ext b a
      simp [y]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hsub]
    simpa [Fin.succ_ne_zero] using h_e_prime_prop
  · refine Fin.cases ?_ (fun b => ?_) b
    · simp only [Fin.cons_zero]
      rw [hcast]
      exact he0
    · simpa using hyb b

theorem theorem_holds_seminorm_lattice (r : ℕ) : bounded_det_property r := by
  induction r with
  | zero =>
    intro N ε _ _ _
    exact ⟨fun b => b.elim0, by rw [Matrix.det_fin_zero]; exact one_ne_zero, fun b => b.elim0⟩
  | succ n ih =>
    intro N ε hε hN h
    classical
    obtain ⟨v, cons_le_sum_pairs, ratio_le_sum_cross⟩ := minimal_integer_vector_exists N hN (Pi.single 0 1) (fun h0 => by simpa using congrFun h0 0)
    obtain ⟨U, V, d, hUV, hvU⟩ := integer_vector_matrix_factorization v cons_le_sum_pairs
    have hVU : V * U = 1 := mul_eq_one_comm.1 hUV
    have h_unit_product : U.map (Int.castRingHom ℝ) * V.map (Int.castRingHom ℝ) = 1 := by
      have h1 := congrArg (Int.castRingHom ℝ).mapMatrix hUV
      rwa [map_mul, map_one] at h1
    have map_mul_eq_one_x : V.map (Int.castRingHom ℝ) * U.map (Int.castRingHom ℝ) = 1 := mul_eq_one_comm.1 h_unit_product
    have h_ih_result_6 : ∀ x, N.comp (Matrix.toLin' (U.map (Int.castRingHom ℝ))) x = 0 → x = 0 := by
      intro x hx
      rw [Seminorm.comp_apply, Matrix.toLin'_apply] at hx
      have h1 := hN _ hx
      calc x = (V.map (Int.castRingHom ℝ) * U.map (Int.castRingHom ℝ)) *ᵥ x := by rw [map_mul_eq_one_x, Matrix.one_mulVec]
        _ = V.map (Int.castRingHom ℝ) *ᵥ (U.map (Int.castRingHom ℝ) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h1, Matrix.mulVec_zero]
    have h_matrix_identity_2 : ∀ θ : Fin (n + 1) → ℤ, θ ≠ 0 → ∃ x, N.comp (Matrix.toLin' (U.map (Int.castRingHom ℝ))) x ≤ 1 ∧
        ε ≤ |∑ a, θ a * x a| := by
      intro θ hθ
      obtain ⟨x, hx1, h_remainder_9⟩ := h (θ ᵥ* V) (fun h0 => hθ (by
        have h1 := congrArg (· ᵥ* U) h0
        simpa [Matrix.vecMul_vecMul, hVU] using h1))
      refine ⟨V.map (Int.castRingHom ℝ) *ᵥ x, ?_, ?_⟩
      · rw [Seminorm.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h_unit_product, Matrix.one_mulVec]
        exact hx1
      · have h1 : ∀ a, ((θ ᵥ* V) a : ℝ) = ((fun i => (θ i : ℝ)) ᵥ* V.map (Int.castRingHom ℝ)) a := fun a => by
          simpa [Function.comp_def] using RingHom.map_vecMul (Int.castRingHom ℝ) V θ a
        have h2 : ∑ a, (θ a : ℝ) * (V.map (Int.castRingHom ℝ) *ᵥ x) a = ∑ a, ((θ ᵥ* V) a : ℝ) * x a := by
          calc ∑ a, (θ a : ℝ) * (V.map (Int.castRingHom ℝ) *ᵥ x) a
              = (fun i => (θ i : ℝ)) ⬝ᵥ (V.map (Int.castRingHom ℝ) *ᵥ x) := rfl
            _ = ((fun i => (θ i : ℝ)) ᵥ* V.map (Int.castRingHom ℝ)) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
            _ = ∑ a, ((θ ᵥ* V) a : ℝ) * x a := by simp only [dotProduct, h1]
        rw [h2]
        exact h_remainder_9
    have exists_orthogonal_nilpotent_element : ∀ u : Fin (n + 1) → ℤ, u ≠ 0 → N.comp (Matrix.toLin' (U.map (Int.castRingHom ℝ))) (Pi.single 0 1) ≤
        N.comp (Matrix.toLin' (U.map (Int.castRingHom ℝ))) (fun a => (u a : ℝ)) := by
      intro u hu
      rw [Seminorm.comp_apply, Seminorm.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
      have hw : (U.map (Int.castRingHom ℝ)).col 0 = fun a => (U a 0 : ℝ) := by
        ext a; simp
      have map_cast_mul : (U.map (Int.castRingHom ℝ) *ᵥ fun a => (u a : ℝ)) = fun a => ((U *ᵥ u) a : ℝ) := by
        ext a
        simpa [Function.comp_def] using (RingHom.map_mulVec (Int.castRingHom ℝ) U u a).symm
      have h_nonzero_2 : U *ᵥ u ≠ 0 := fun h0 => hu (by
        have h1 := congrArg (V *ᵥ ·) h0
        simpa [Matrix.mulVec_mulVec, hVU] using h1)
      rw [hw, map_cast_mul]
      refine le_trans ?_ (ratio_le_sum_cross _ h_nonzero_2)
      have hd : d ≠ 0 := by
        rintro rfl
        exact cons_le_sum_pairs (funext fun a => by simp [hvU a])
      have h_val_lt_one_9 : (fun a => (v a : ℝ)) = (d : ℝ) • fun a => (U a 0 : ℝ) := by
        ext a; simp [hvU a]
      rw [h_val_lt_one_9, map_smul_eq_mul, Real.norm_eq_abs]
      have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd
      nlinarith [apply_nonneg N fun a => (U a 0 : ℝ)]
    obtain ⟨e, h_reindex_result, he⟩ := bounded_det_inductive_step ih _ ε hε h_ih_result_6 h_matrix_identity_2 exists_orthogonal_nilpotent_element
    exact seminorm_bounded_integer_matrix N _ U V hUV e h_reindex_result fun b => by
      simpa [Seminorm.comp_apply, Matrix.toLin'_apply] using he b

end bounded_height_framework_2.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.seminorm_lattice

namespace bounded_height_framework_2.V.adelic_transcendence_setup.modular_forms_eisenstein_galois

theorem dirichlet_approximation_property_holds : seminorm_lattice := fun r => seminorm_lattice.theorem_holds_seminorm_lattice r

end bounded_height_framework_2.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
