import Proofs.integer_adjugate_lattice

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.matroid_isomorphism
open Matrix structure_good_function
open L (parabolic_automorphism_structure ad_linear_map_simultaneous_diagonalization_lie ad_antisymmetric_simultaneous_diagonalization_lie)
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {T S : Submodule K (vec_2 n K)} {A B e f f' g g' : sq_matrix n K}
section
variable (R : weight_space_structure L T)
theorem smul_zero_is_zero (i) (y : vec_2 n K) : ∃ c : K, R.π i *ᵥ y = c • R.z i :=
  (Submodule.mem_span_singleton.1 ((R.dec y).2 i)).imp fun _ h => h.symm
theorem pi_k_right_eigenvalue {s} (m : s ∈ T) (y : vec_2 n K) : ad L K s *ᵥ y = ∑ i, R.α i s • R.π i *ᵥ y := by
  have e := (R.span_covers_top s m).1 _ (R.dec y).1
  rw [mulVec_sub, sub_eq_zero, mulVec_sum] at e
  refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨c, h⟩ := smul_zero_is_zero R i y
  rw [h, mulVec_smul, ((R.span_covers_top s m).2 i).1, smul_comm]
theorem pi_k_left_eigenvalue {s} (m : s ∈ T) (j) (y : vec_2 n K) : R.π j *ᵥ ad L K s *ᵥ y = R.α j s • R.π j *ᵥ y := by
  rw [pi_k_right_eigenvalue R m, mulVec_sum, Finset.sum_eq_single j (fun i _ d => ?_) (by simp)]
  · obtain ⟨c, h⟩ := smul_zero_is_zero R j y
    rw [h, mulVec_smul, mulVec_smul, (R.existence_of_commuting_projection j).2.1]
  · obtain ⟨c, h⟩ := smul_zero_is_zero R i y
    rw [h, mulVec_smul, mulVec_smul, (R.existence_of_commuting_projection i).2.2.1 j d.symm, smul_zero, smul_zero]
theorem iterate_R_ge_two [CharZero K] (i) : ∃ s ∈ T, R.α i s ≠ 0 :=
  ⟨_, (R.co i).1, by rw [((R.co i).2.2 i).1, (R.co i).2.1]; norm_num⟩
variable [CharZero K] (a : ∀ s ∈ T, A * ad L K s = ad L K s * A)
include a
theorem row_update_single (i) : ∃ c : K, A *ᵥ R.z i = c • R.z i := by
  have k : ∀ s ∈ T, ad L K s *ᵥ A *ᵥ R.z i = R.α i s • A *ᵥ R.z i := fun s m => by
    rw [mulVec_mulVec, ← a s m, ← mulVec_mulVec, ((R.span_covers_top s m).2 i).1, mulVec_smul]
  obtain ⟨s, m, d⟩ := iterate_R_ge_two R i
  have e := (k s m).symm.trans (pi_k_right_eigenvalue R m _)
  rw [Finset.sum_eq_single i (fun j _ q => ?_) (by simp)] at e
  · exact (smul_zero_is_zero R i _).imp fun _ h => (smul_right_injective _ d e).trans h
  · refine smul_eq_zero_of_right _ (by_contra fun z => q (R.inj j i fun s m => smul_left_injective K z ?_))
    exact (pi_k_left_eigenvalue R m j _).symm.trans (by rw [k s m, mulVec_smul])
include R
theorem tor : ∀ s ∈ T, A *ᵥ s ∈ T := fun y u => by
  have := (R.dec (A *ᵥ y)).1
  rwa [Finset.sum_eq_zero fun j _ => ?_, sub_zero] at this
  obtain ⟨s, m, d⟩ := iterate_R_ge_two R j
  have e := pi_k_left_eigenvalue R m j (A *ᵥ y)
  rw [mulVec_mulVec y, ← a s m, ← mulVec_mulVec, (R.span_covers_top s m).1 y u, mulVec_zero, mulVec_zero] at e
  exact (smul_eq_zero.1 e.symm).resolve_left d
theorem special_perm_commutes_with_product (b : parabolic_automorphism_structure L B) (t : ∀ s ∈ T, B *ᵥ s = s) : A * B = B * A := ext_iff_mulVec.2 fun y => by
  have m := (R.dec y).1
  rw [← sub_add_cancel y (∑ i, R.π i *ᵥ y), mulVec_add, mulVec_add, mulVec_sum, mulVec_sum, ← mulVec_mulVec, ← mulVec_mulVec,
    t _ m, t _ (tor R a _ m)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨c, h⟩ := smul_zero_is_zero R i y
  obtain ⟨c₁, h₁⟩ := row_update_single R a i
  obtain ⟨c₂, h₂⟩ := row_update_single R (A := B) (fun s u => by rw [b s, t s u]) i
  simp only [h, ← mulVec_mulVec, mulVec_smul, h₁, h₂]
  rw [smul_comm c₁]
end
theorem intertwiner_preserves_lo {h : vec_2 n K} (a : parabolic_automorphism_structure L A) (t : A *ᵥ h = h) (i) : lo L h i ≤ (lo L h i).comap A.mulVecLin :=
  iSup₂_le fun j q x m => (le_iSup₂_of_le (f := fun j (_ : j ≤ i) => wt L h j) j q le_rfl : wt L h j ≤ lo L h i)
    (Module.End.mem_eigenspace_iff.2 (show ad L K h *ᵥ A *ᵥ x = (j : K) • A *ᵥ x by
      conv_lhs => rw [← t, ← a.commutator_x, show ad L K h *ᵥ x = (j : K) • x from Module.End.mem_eigenspace_iff.1 m, mulVec_smul]))
theorem iterate_f_bound {v : Val K} {h w : vec_2 n K} {r : ℝ} (p : 0 ≤ r) (N : ∀ i, witt_congruence_pair v r (lo L w i) (lo L h i) ∧ witt_congruence_pair v r (lo L h i) (lo L w i))
    {k : GL (Fin n) K} (a : k ∈ bounded_kernel_set L v 1) (t : k ∈ of_lb_and w) : k ∈ peirce_condition L v h r := by
  have H : ∀ k : GL (Fin n) K, k ∈ bounded_kernel_set L v 1 → k ∈ of_lb_and w → lifting_condition_integrality_embedding_bounded v 1 k.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → OpSubgroupStructure v s x →
      ∃ y ∈ lo L h i, OpSubgroupStructure v s y ∧ OpSubgroupStructure v (|r| * s) (k.1 *ᵥ x - y) := fun k a t => ⟨a.2.1.1, fun i x m s q b => by
    have c : lifting_condition_integrality_embedding_bounded v 1 k.1 := a.2.1.1
    obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := (N i).2 x m s q b
    obtain ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := (N i).1 (k.1 *ᵥ y) (intertwiner_preserves_lo (group_G_membership.1 a.1).1 (stabilizer_membership.1 t) i one_le_y_x) s q
      (one_mul s ▸ c.fin_enum_to_poly_ring y2 one_pos.le q)
    refine ⟨z, integer_matrix_one, total_scale, ?_⟩
    rw [abs_of_nonneg p, show k.1 *ᵥ x - z = k.1 *ᵥ (x - y) + (k.1 *ᵥ y - z) by rw [mulVec_sub]; abel]
    exact OpSubgroupStructure.add (one_mul (r * s) ▸ c.fin_enum_to_poly_ring h_zero_set_cover one_pos.le (mul_nonneg p q)) power_p_minus_one_in_closure⟩
  exact ⟨H k a t, H k⁻¹ (inv_mem a) (inv_mem t)⟩
theorem Z_satisfies_relation {v : Val K} {r : ℝ} (p : 0 ≤ r) (P : Submodule K (vec_2 n K)) : witt_congruence_pair v r P P := fun x m s q b =>
  ⟨x, m, b, fun i => by simpa using mul_nonneg p q⟩

variable (L S) in
def growth_condition_siegel_parabolic_covering (f : sq_matrix n K) : Prop := f * f = f ∧ fᵀ * transpose_relation L K = transpose_relation L K * f ∧ (∀ x, f *ᵥ x ∈ S) ∧
  ∀ a ∈ S, f * ad L K a * f = ad L K a * f
variable (L S) in
def decision_tree_structure (f : sq_matrix n K) : Prop := growth_condition_siegel_parabolic_covering L S f ∧ f ≠ 0 ∧ ∀ f', growth_condition_siegel_parabolic_covering L S f' → f * f' = 0 ∨ f' * f = f
theorem growth_condition_siegel_parabolic_covering.matrix_conjugate (w : growth_condition_siegel_parabolic_covering L S f) (i : g * g' = 1) (i' : g' * g = 1) (a : parabolic_automorphism_structure L g) (s : ∀ x ∈ S, g *ᵥ x ∈ S) (s' : ∀ x ∈ S, g' *ᵥ x ∈ S) :
    growth_condition_siegel_parabolic_covering L S (g * f * g') := by
  have c : ∀ X : sq_matrix n K, g' * (g * X) = X := fun X => by rw [← mul_assoc, i', one_mul]
  have matrix_right_inverse : gᵀ * transpose_relation L K = transpose_relation L K * g' := by conv_rhs => rw [← a.transpose_relation i, mul_assoc, i, mul_one]
  have matrix_left_inverse : g'ᵀ * transpose_relation L K = transpose_relation L K * g := by conv_rhs => rw [← (a.action_preserves_membership i).transpose_relation i', mul_assoc, i', mul_one]
  refine ⟨?_, ?_, fun x => ?_, fun x m => ?_⟩
  · simp only [mul_assoc, c]
    rw [← mul_assoc f, w.1]
  · simp only [transpose_mul, mul_assoc, matrix_right_inverse]
    rw [← mul_assoc fᵀ, w.2.1, mul_assoc, ← mul_assoc g'ᵀ, matrix_left_inverse, mul_assoc]
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact s _ (w.2.2.1 _)
  · have t : ∀ Y, f * (ad L K (g' *ᵥ x) * (f * Y)) = ad L K (g' *ᵥ x) * (f * Y) := fun Y => by
      simp only [← mul_assoc, w.2.2.2 _ (s' x m)]
    have e := a.ad_linear_expansion i (g' *ᵥ x)
    rw [mulVec_mulVec, i, one_mulVec] at e
    simp only [e, mul_assoc, c, t]
theorem decision_tree_structure.transpose_2 (m : decision_tree_structure L S f) (Φ Ψ : sq_matrix n K → sq_matrix n K) (u : ∀ a b, Φ (a * b) = Φ a * Φ b) (z : ∀ a, Φ a = 0 ↔ a = 0)
    (i : ∀ a, Φ (Ψ a) = a) (h : ∀ a, growth_condition_siegel_parabolic_covering L S a → growth_condition_siegel_parabolic_covering L S (Φ a)) (h' : ∀ a, growth_condition_siegel_parabolic_covering L S a → growth_condition_siegel_parabolic_covering L S (Ψ a)) : decision_tree_structure L S (Φ f) :=
  ⟨h _ m.1, mt (z f).1 m.2.1, fun a w => (m.2.2 _ (h' a w)).imp (fun e => by rw [← i a, ← u, z, e]) fun e => by rw [← i a, ← u, e]⟩
theorem decision_tree_structure.matrix_conjugate (m : decision_tree_structure L S f) (i : g * g' = 1) (i' : g' * g = 1) (a : parabolic_automorphism_structure L g) (s : ∀ x ∈ S, g *ᵥ x ∈ S) (s' : ∀ x ∈ S, g' *ᵥ x ∈ S) :
    decision_tree_structure L S (g * f * g') := by
  have c : ∀ X : sq_matrix n K, g' * (g * X) = X := fun X => by rw [← mul_assoc, i', one_mul]
  have c' : ∀ X : sq_matrix n K, g * (g' * X) = X := fun X => by rw [← mul_assoc, i, one_mul]
  exact m.transpose_2 (g * · * g') (g' * · * g) (fun _ _ => by simp only [mul_assoc, c])
    (fun x => ⟨fun e => by simpa only [mul_assoc, c, i', mul_one, mul_zero, zero_mul] using congrArg (g' * · * g) e,
      fun e => by simp only [e, mul_zero, zero_mul]⟩) (fun _ => by simp only [mul_assoc, c', i, mul_one])
    (fun _ w => w.matrix_conjugate i i' a s s') fun _ w => w.matrix_conjugate i' i (a.action_preserves_membership i) s' s
section
variable (σ : K ≃+* K)
theorem col_mulVec_multiplicative {m : ℕ} (A : Matrix (Fin m) (Fin n) K) (x : vec_2 n K) : A.map σ *ᵥ σ ∘ x = σ ∘ (A *ᵥ x) :=
  funext fun i => ((σ : K →+* K).map_mulVec A x i).symm
theorem ad_commutes_with_ring_hom_map (x : vec_2 n K) : ad L K (σ ∘ x) = (ad L K x).map σ := map_ad_map (σ : K →+* K) x
theorem sigma_symm_inverse (x : vec_2 n K) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem approx_mul_approximation_data_main (A B : sq_matrix n K) : A.map σ * B.map σ = (A * B).map σ := (Matrix.map_mul (f := σ)).symm
variable (s : ∀ τ : K ≃+* K, ∀ x ∈ S, τ ∘ x ∈ S)
include s
theorem growth_condition_siegel_parabolic_covering.map (w : growth_condition_siegel_parabolic_covering L S f) : growth_condition_siegel_parabolic_covering L S (f.map σ) := by
  have k : (transpose_relation L K).map σ = transpose_relation L K := Matrix.ext fun _ _ => map_intCast σ _
  refine ⟨by rw [approx_mul_approximation_data_main, w.1], by rw [← k, ← transpose_map, approx_mul_approximation_data_main, approx_mul_approximation_data_main, w.2.1], fun x => ?_, fun x m => ?_⟩
  · rw [← sigma_symm_inverse σ x, col_mulVec_multiplicative]
    exact s _ _ (w.2.2.1 _)
  · rw [← sigma_symm_inverse σ x, ad_commutes_with_ring_hom_map, approx_mul_approximation_data_main, approx_mul_approximation_data_main, approx_mul_approximation_data_main, w.2.2.2 _ (s _ _ m)]
theorem decision_tree_structure.map (m : decision_tree_structure L S f) : decision_tree_structure L S (f.map σ) := m.transpose_2 (·.map σ) (·.map σ.symm) (fun _ _ => (approx_mul_approximation_data_main σ _ _).symm)
  (fun _ => ⟨fun e => Matrix.ext fun i j => σ.map_eq_zero_iff.1 (congrFun₂ e i j), fun e => Matrix.ext fun i j => σ.map_eq_zero_iff.2 (congrFun₂ e i j)⟩)
  (fun _ => Matrix.ext fun _ _ => σ.apply_symm_apply _) (fun _ w => w.map σ s) fun _ w => w.map σ.symm s
end
theorem and_implies_rational_embedding_idempotent (m : theta_function_properties_trace_identities_and_valuation_bounds L e) (w : growth_condition_siegel_parabolic_covering L S e) : decision_tree_structure L S e := by
  obtain ⟨i, -, c, ⟨x, d⟩, m⟩ := m
  have exp_decay_factor : ∀ y, e *ᵥ e *ᵥ y = e *ᵥ y := fun y => by rw [mulVec_mulVec, i]
  have k : ∀ {f : sq_matrix n K}, growth_condition_siegel_parabolic_covering L S f → ∀ a ∈ S, ∀ y ∈ LinearMap.range f.mulVecLin, ad L K a *ᵥ y ∈ LinearMap.range f.mulVecLin :=
    fun {f} w a u _ ⟨y, q⟩ => ⟨ad L K a *ᵥ f *ᵥ y, by
      rw [← q, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, w.2.2.2 a u]⟩
  refine ⟨w, fun z => d (by rw [z, mul_zero]), fun f w' => (m (_ ⊓ LinearMap.range f.mulVecLin) inf_le_left fun a y u =>
    ⟨k w _ (w.2.2.1 a) y u.1, k w' _ (w.2.2.1 a) y u.2⟩).imp (fun z => ?_) fun z => ext_iff_mulVec.2 fun y => ?_⟩
  · refine (m (_ ⊓ ⨅ a, LinearMap.ker (ad L K (e *ᵥ a)).mulVecLin) inf_le_left fun a y u => ?_).elim
      (fun o => ext_iff_mulVec.2 fun y => ?_) fun o => (d (ext_iff_mulVec.2 fun y => ?_)).elim
    · rw [show ad L K (e *ᵥ a) *ᵥ y = 0 from (Submodule.mem_iInf _).1 u.2 a]
      exact zero_mem _
    · rw [zero_mulVec, ← mulVec_mulVec]
      refine o.le ⟨⟨_, rfl⟩, (Submodule.mem_iInf _).2 fun a => show ad L K (e *ᵥ a) *ᵥ e *ᵥ f *ᵥ y = 0 from ?_⟩
      have : ad L K (e *ᵥ a) *ᵥ f *ᵥ y = 0 := z.le ⟨by
        rw [ad_antisymmetric_simultaneous_diagonalization_lie]
        exact neg_mem (k w _ (w'.2.2.1 y) _ ⟨a, rfl⟩), k w' _ (w.2.2.1 a) _ ⟨y, rfl⟩⟩
      rw [mulVec_mulVec, c _ (exp_decay_factor a), ← mulVec_mulVec, this, mulVec_zero]
    · rw [zero_mulVec, ← mulVec_mulVec]
      exact (Submodule.mem_iInf _).1 (o.ge ⟨y, rfl⟩).2 x
  · obtain ⟨b, q⟩ := (z.ge ⟨y, rfl⟩).2
    rw [← mulVec_mulVec, ← show f *ᵥ b = e *ᵥ y from q, mulVec_mulVec, w'.1]
variable (d : (transpose_relation L K).det ≠ 0)
include d
theorem swap (a : fᵀ * transpose_relation L K = transpose_relation L K * f) (a' : f'ᵀ * transpose_relation L K = transpose_relation L K * f') (e : f' * f = f) : f * f' = f :=
  ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← a, mul_assoc, ← a', ← mul_assoc, ← transpose_mul, e])
theorem decision_tree_structure.multidim_character_sum (m : decision_tree_structure L S f) (m' : decision_tree_structure L S f') (q : f ≠ f') : f * f' = 0 := (m.2.2 f' m'.1).resolve_right fun e =>
  (m'.2.2 f m.1).elim (fun z => m.2.1 (e.symm.trans z)) fun e' => q ((swap d m.1.2.1 m'.1.2.1 e).symm.trans e')
theorem low_map_injective : LinearIndependent K (Subtype.val : {f // decision_tree_structure L S f} → sq_matrix n K) := linearIndependent_iff'.2 fun s c e i m => by
  have := congrArg (i.1 * ·) e
  simp only [Finset.mul_sum, mul_smul_comm, mul_zero] at this
  rw [Finset.sum_eq_single_of_mem i m fun j _ q => by rw [i.2.multidim_character_sum d j.2 fun z => q (Subtype.ext z.symm), smul_zero], i.2.1.1] at this
  exact (smul_eq_zero.1 this).resolve_right i.2.2.1
theorem lift_matrix_invariance {Γ : Type} [Group Γ] (r : Γ →* sq_matrix n K) (a : ∀ g, parabolic_automorphism_structure L (r g)) (s : ∀ g, ∀ x ∈ S, r g *ᵥ x ∈ S) : ∃ Γ₀ : Subgroup Γ,
    Γ₀.index ≠ 0 ∧ Γ₀.index ≤ (Module.finrank K (sq_matrix n K)).factorial ∧ ∀ g ∈ Γ₀, ∀ f, decision_tree_structure L S f → f * r g = r g * f := by
  have i : ∀ g, r g * r g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have i' : ∀ g, r g⁻¹ * r g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let act : MulAction Γ {f // decision_tree_structure L S f} :=
    { smul := fun g f => ⟨r g * f.1 * r g⁻¹, f.2.matrix_conjugate (i g) (i' g) (a g) (s g) (s _)⟩
      one_smul := fun f => Subtype.ext (show r 1 * f.1 * r 1⁻¹ = f.1 by rw [inv_one, map_one, one_mul, mul_one])
      mul_smul := fun g g' f => Subtype.ext (show r (g * g') * f.1 * r (g * g')⁻¹ = r g * (r g' * f.1 * r g'⁻¹) * r g⁻¹ by
        simp only [_root_.mul_inv_rev, map_mul, mul_assoc]) }
  have fin := (low_map_injective (S := S) d).finite
  have encard_le_implies_fintype_card_le := Fintype.ofFinite {f // decision_tree_structure L S f}
  refine ⟨(MulAction.toPermHom Γ {f // decision_tree_structure L S f}).ker, ?_, ?_, fun g m f u => ?_⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (Nat.card_perm.trans_le (Nat.factorial_le ?_))
    rw [Nat.card_eq_fintype_card]
    exact (low_map_injective d).fintype_card_le_finrank
  · have e : r g * f * r g⁻¹ = f := congrArg (fun p : Equiv.Perm {f // decision_tree_structure L S f} => (p ⟨f, u⟩).1) (MonoidHom.mem_ker.1 m)
    conv_lhs => rw [← e, mul_assoc, i', mul_one]
end almost_complex_lattice_automorphic.weight_decomposition_proximity.matroid_isomorphism
