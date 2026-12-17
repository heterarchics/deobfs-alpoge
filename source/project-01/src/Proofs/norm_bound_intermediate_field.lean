import Proofs.subvariety_integrality
set_option autoImplicit false

namespace transcendence_bounded_freeness.weighted_family
open MvPolynomial IntermediateField reduction_valuation_roth E291425 ENNReal Matrix
noncomputable section
variable (σ : ultrafilter_limit_structure_reduction_valuation_roth) {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] {c : ℝ≥0∞}

theorem valuation_degree_bound_norm_and_integral_dependence {a : ι → σ.Q} (b : κ → σ.Q) (b' : κ' → σ.Q) (ha : a ≠ 0) (p : ℕ) (h : ∀ O, sup_valuation_of_finite_family O a ^ p ≤ sup_valuation_of_finite_family O b * sup_valuation_of_finite_family O b') :
    p * σ.norm_tuple a ≤ σ.norm_tuple b + σ.norm_tuple b' := by
  have n := ((pow_pos (max_valuation_positive_norm_and_integral_dependence ⊤ ha) p).trans_le (h ⊤)).ne'
  have index_three : b ≠ 0 := fun e => left_ne_zero_of_mul n (le_zero_iff.1 (Finset.sup_le fun _ _ => by simp [e]))
  have box_power : b' ≠ 0 := fun e => right_ne_zero_of_mul n (le_zero_iff.1 (Finset.sup_le fun _ _ => by simp [e]))
  rw [← σ.product_additive index_three box_power]
  refine (σ.valuation_bound_by_minpoly_degree a _ ha p 1 one_ne_zero fun O _ => ?_).trans_eq (by rw [Nat.cast_one, one_mul])
  obtain ⟨m, -, e⟩ := max_valuation_attained_norm_and_integral_dependence O index_three
  obtain ⟨m', -, e'⟩ := max_valuation_attained_norm_and_integral_dependence O box_power
  rw [map_one, one_mul, pow_one]
  refine (h O).trans ?_
  rw [e, e', ← map_mul]
  exact each_coord_bounded_by_max O (fun p : κ × κ' => b p.1 * b' p.2) (m, m')
theorem hensel_derivative_val_one_factorization {a b d g : σ.Q} (hg : g ≠ 0) (ha : c * σ.norm_tuple ![1, a] ≠ ⊤) (hb : c * σ.norm_tuple ![1, b] ≠ ⊤)
    (h : ∀ O : ValuationSubring σ.Q, O.valuation g * max 1 (O.valuation d) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) :
    c * σ.norm_tuple ![1, d] ≠ ⊤ :=
  ne_top_of_le_ne_top (add_ne_top.2 ⟨ha, hb⟩) ((mul_le_mul_right (σ.valuation_subring_measure_bound hg fun O _ => h O) c).trans_eq (mul_add _ _ _))
theorem one_subfield_membership : c * σ.norm_tuple ![1, 1] ≠ ⊤ := by
  rw [show (![1, 1] : Fin 2 → σ.Q) = fun _ => 1 from funext fun i => by fin_cases i <;> rfl, σ.constant_zero_ultraproduct_valuation_measure, mul_zero]
  exact zero_ne_top
def kernel_sub (c : ℝ≥0∞) : Subfield σ.Q where
  carrier := {a | c * σ.norm_tuple ![1, a] ≠ ⊤}
  one_mem' := one_subfield_membership σ
  zero_mem' := hensel_derivative_val_one_factorization σ one_ne_zero (one_subfield_membership σ) (one_subfield_membership σ) fun O => by simp
  neg_mem' h := hensel_derivative_val_one_factorization σ one_ne_zero h (one_subfield_membership σ) fun O => by simp
  mul_mem' h h' := hensel_derivative_val_one_factorization σ one_ne_zero h h' fun O => by
    rw [map_one, one_mul, map_mul]
    exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) (mul_le_mul' (le_max_right _ _) (le_max_right _ _))
  add_mem' h h' := hensel_derivative_val_one_factorization σ one_ne_zero h h' fun O => by
    rw [map_one, one_mul]
    exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) (Valuation.map_add_le _
      (le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)) (le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _)))
  inv_mem' a h := by
    rcases eq_or_ne a 0 with rfl | a0
    · rwa [_root_.inv_zero]
    refine hensel_derivative_val_one_factorization σ a0 h (one_subfield_membership σ) fun O => ?_
    rw [mul_max, ← map_mul, mul_inv_cancel₀ a0, map_one, max_self, mul_one, mul_one, max_comm]
def K (c : ℝ≥0∞) : IntermediateField ℚ σ.Q := (kernel_sub σ c).toIntermediateField fun q => by
  simpa using SubfieldClass.ratCast_mem (K0 σ c) q
theorem intermediate_field_norm_characterization {v : ι → σ.Q} : homogeneous_prime_annihilator (K σ c) v ↔ c * σ.norm_tuple v ≠ ⊤ := by
  classical
  rcases eq_or_ne v 0 with rfl | v0
  · exact iff_of_true ⟨1, one_ne_zero, fun _ => (mul_zero (1 : σ.Q)).symm ▸ zero_mem _⟩
      ((congrArg (c * ·) (σ.constant_zero_ultraproduct_valuation_measure 0)).trans_ne (by simp))
  have n (a : σ.Q) : (![1, a] : Fin 2 → σ.Q) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  refine ⟨fun ⟨s, s0, h⟩ => ?_, fun h => ?_⟩
  · have (t : Finset ι) : ∃ (τ : Type) (_ : Fintype τ) (b : τ → σ.Q), c * σ.norm_tuple b ≠ ⊤ ∧ (∃ l, b l = 1) ∧ ∀ j ∈ t, ∃ l, s * v j = b l := by
      induction t using Finset.induction_on with
      | empty => exact ⟨_, _, _, one_subfield_membership σ, ⟨0, rfl⟩, by simp⟩
      | insert j t _ ih =>
        obtain ⟨τ, _, b, h1, ⟨l, h2⟩, h3⟩ := ih
        refine ⟨τ × Fin 2, inferInstance, fun p => b p.1 * ![1, s * v j] p.2, ?_, ⟨(l, 0), (mul_one _).trans h2⟩, fun i hi => ?_⟩
        · rw [σ.product_additive (fun e => one_ne_zero (h2.symm.trans (congrFun e l))) (n _), mul_add]
          exact add_ne_top.2 ⟨h1, h j⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact ⟨(l, 1), by simp [h2]⟩
        · exact (h3 i hi).elim fun m e => ⟨(m, 0), e.trans (mul_one _).symm⟩
    obtain ⟨τ, _, b, h1, -, h3⟩ := this Finset.univ
    rw [← σ.conjugation_element_smul_zeta v s0]
    exact ne_top_of_le_ne_top h1 (mul_le_mul_right (σ.measure_monotonicity_subset (smul_ne_zero s0 v0)
      fun j => h3 j (Finset.mem_univ j)) c)
  · obtain ⟨m, m0⟩ := Function.ne_iff.1 v0
    rw [← σ.conjugation_element_smul_zeta v (inv_ne_zero m0)] at h
    exact ⟨_, inv_ne_zero m0, fun j => ne_top_of_le_ne_top h (mul_le_mul_right (σ.measure_monotonicity_subset
      (b := (v m)⁻¹ • v) (n ((v m)⁻¹ * v j))
      (Fin.forall_fin_two.2 ⟨⟨m, (inv_mul_cancel₀ m0).symm⟩, ⟨j, rfl⟩⟩)) c)⟩
theorem top_intermediate_field_norm_zero {v : ι → σ.Q} : homogeneous_prime_annihilator (K σ ⊤) v ↔ σ.norm_tuple v = 0 := by
  rw [intermediate_field_norm_characterization, top_mul']
  split_ifs with h <;> simp [h]

theorem to_end : emptiness_of_extension := fun main_result_5_2 _ hb cr σ => ⟨fun D => by
  obtain ⟨A, B, Y, hB, hY, h⟩ := cr σ D
  obtain ⟨C₀, C0, hC⟩ := hb σ D
  have hF := (main_result_5_2 σ D.toexterior_clifford_module_structure).2.1
  have two := D.two
  let G := MvPolynomial.map (algebraMap D.E σ.Q) (A.P 0 ⟨0, A.ne⟩)
  have germ_at_zero : G ∉ D.I := fun q => (A.ind 0).ne_zero ⟨0, A.ne⟩ (Ideal.Quotient.eq_zero_iff_mem.2 (show A.P 0 ⟨0, A.ne⟩ ∈ D.J from q))
  have hG : G.IsHomogeneous _ := (A.hom 0 _).map _
  let Z := {z : Fin (D.M + 1) → σ.Q | σ.norm_tuple z ≠ ⊤ ∧ is_pull_family D.I z ∧ (∃ j, aeval z (A.P 0 j) ≠ 0) ∧
    homogeneous_prime_annihilator (K σ ⊤) (B 0 *ᵥ fun j => aeval z (A.P 0 j)) ∧ homogeneous_prime_annihilator (K σ ⊤) (B 1 *ᵥ fun j => aeval z (A.P 1 j))}
  have st (x) (hx : x ∈ D.P) : ∃ c : σ.Q, c ≠ 0 ∧ c • primrec_fst_of_tuple D.F x ∈ D.P :=
    (D.stab_u x hx).imp fun c q => ⟨left_ne_zero_of_smul q.1, q⟩
  have hY' : dense_predicate D.I {x | x ∈ Z ∧ primrec_fst_of_tuple D.F x ∈ Z} := fun H e hH n => by
    obtain ⟨x, hx, q⟩ := hY _ _ ((hH.mul hG).mul (hG.aeval D.F hF)) fun o => (D.prime.mem_or_mem o).elim
      (fun o => (D.prime.mem_or_mem o).elim n germ_at_zero) fun o => germ_at_zero (affine_set D.prime D.hom hF (by omega) D.maps D.nd o)
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at q
    obtain ⟨p, r⟩ := h x hx
    obtain ⟨c, c0, hc⟩ := st x p
    exact ⟨x, ⟨⟨ne_top_of_le_ne_top C0 (hC x p), p.2.1, ⟨_, (aeval_map_algebraMap σ.Q x _).symm.trans_ne q.1.2⟩,
      (top_intermediate_field_norm_zero σ).2 (r 0 _ (.inl rfl)), (top_intermediate_field_norm_zero σ).2 (r 1 _ (.inl rfl))⟩,
      ne_top_of_le_ne_top C0 ((σ.conjugation_element_smul_zeta _ c0).ge.trans (hC _ hc)),
      fun P hP => (aeval_bind₁ x D.F P).symm.trans (p.2.1 (D.maps P hP)),
      ⟨_, ((aeval_bind₁ x D.F G).trans (aeval_map_algebraMap σ.Q _ _)).symm.trans_ne q.2⟩,
      (top_intermediate_field_norm_zero σ).2 (r 0 _ (.inr rfl)), (top_intermediate_field_norm_zero σ).2 (r 1 _ (.inr rfl))⟩, q.1.1⟩
  obtain ⟨N, T, u, hN, hT, z, hz, z0⟩ := adjoin_element_reduction_mod_p (Y := Z) D.prime D.transfer_ideal_transfer.1 D.transfer_ideal_transfer.2 (A.hom 0) (A.hom 1) A.mul (hB 0) (hB 1)
    (fun H e hH n => (hY' H e hH n).imp fun x q => ⟨q.1.1, q.2⟩) fun z hz => hz.2
  have u' := mul_eq_one_comm.1 u
  have iN (v) (q : N *ᵥ v = 0) : v = 0 := by rw [← one_mulVec v, ← u, ← mulVec_mulVec, q, mulVec_zero]
  have t_injective (v) (q : T *ᵥ v = 0) : v = 0 := by rw [← one_mulVec v, ← u', ← mulVec_mulVec, q, mulVec_zero]
  have p1 (z) (hz : z ∈ Z) (s : σ.Q) (s0 : s ≠ 0) : homogeneous_prime_annihilator (K σ 1) (s • z) := by
    rw [intermediate_field_norm_characterization, one_mul, σ.conjugation_element_smul_zeta _ s0]
    exact hz.1
  have seq_q_param_toM : σ.norm_tuple (Function.uncurry T) ≠ ⊤ := by
    obtain ⟨r, poly_f, hr⟩ := hT z hz
    obtain ⟨s, s0, hs⟩ := extend_derivations_to_adjoin (E := K σ 1) iN (fun j => by
      obtain ⟨y, hy, s, s0, e⟩ := hN j
      exact (e ▸ p1 y hy s s0 : homogeneous_prime_annihilator _ (N.col j))) (t := r • T *ᵥ z)
      (fun j => ⟨mul_ne_zero poly_f (z0 j), ne_top_of_le_ne_top (hr j) (mul_le_mul_left le_top _)⟩)
      (by rw [mulVec_smul, mulVec_mulVec, u', one_mulVec]; exact p1 z hz r poly_f)
    rw [← one_mul (σ.norm_tuple _), ← intermediate_field_norm_characterization]
    refine ⟨s⁻¹ * 1, by simpa, fun p => scaled_entry_in_subfield iN s0 hs (t := T.col p.2) (fun i => ?_) p.1⟩
    rw [one_mul, show (N *ᵥ T.col p.2) i = (N * T) i p.2 from rfl, u', Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  obtain ⟨c, s, c0, hs, map_aeval_2⟩ := valuation_bound_via_invertible_matrix D.prime D.hom hF D.nd hY' u fun x hx => ⟨hx.1.2.1, hT _ hx.1, hT _ hx.2⟩
  have S0 : ⨆ x : D.P, σ.norm_tuple (T *ᵥ x.1) = 0 := by_contra fun n => by
    refine (ENNReal.half_lt_self n (ne_top_of_le_ne_top (add_ne_top.2 ⟨seq_q_param_toM, C0⟩) (iSup_le fun x => ?_))).not_ge (iSup_le fun x => ?_)
    · have := valuation_degree_bound_norm_and_integral_dependence σ _ _ (mt (t_injective _) x.2.1) 1 fun O => (pow_one _).trans_le (valuation_of_matrix_vec_mul_bound O T x.1)
      rw [Nat.cast_one, one_mul] at this
      exact this.trans (add_le_add le_rfl (hC _ x.2))
    obtain ⟨d, d0, hd⟩ := st _ x.2
    have := valuation_degree_bound_norm_and_integral_dependence σ _ _ (mt (t_injective _) x.2.1) _ (map_aeval_2 x.1 x.2.2.1 x.2.1)
    rw [(top_intermediate_field_norm_zero σ).1 ⟨1, one_ne_zero, fun a : s => mul_mem (one_mem _) (hs a.1 a.2)⟩, zero_add, σ.conjugation_element_smul_zeta _ c0,
      ← σ.conjugation_element_smul_zeta (T *ᵥ term_app D.F x.1) d0, ← mulVec_smul] at this
    rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ofNat_ne_top), mul_comm]
    exact (mul_le_mul_left (by exact_mod_cast two) _).trans (this.trans (le_iSup (fun x : D.P => σ.norm_tuple (T *ᵥ x.1)) ⟨_, hd⟩))
  have p0 (x) (hx : x ∈ D.P) : homogeneous_prime_annihilator (K σ ⊤) (T *ᵥ x) := (top_intermediate_field_norm_zero σ).2 (ENNReal.iSup_eq_zero.1 S0 ⟨x, hx⟩)
  obtain ⟨t, t0, ht⟩ := extend_derivations_to_adjoin t_injective (fun j => (mulVec_single_one T j ▸ p0 _ (D.frame.2 j) : homogeneous_prime_annihilator _ (T.col j))) (t := 1)
    (fun _ => ⟨one_ne_zero, one_mem _⟩) (p0 _ D.frame.1)
  refine one_ne_zero (D.one.symm.trans ((top_intermediate_field_norm_zero σ).1 ⟨1, one_ne_zero, fun p => ?_⟩))
  obtain ⟨r, poly_f, hr⟩ := p0 _ (D.mem p.1).1
  have := div_mem (scaled_entry_in_subfield t_injective t0 ht hr p.2) (scaled_entry_in_subfield t_injective t0 ht hr 0)
  rwa [mul_div_mul_left _ _ (mul_ne_zero (inv_ne_zero t0) poly_f), (D.mem p.1).2, div_one, ← one_mul (D.y p.1 p.2)] at this⟩

end
end transcendence_bounded_freeness.weighted_family
