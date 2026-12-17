import Proofs.weight_space_adjoint_action
import Proofs.twisted_lie_algebra_projection

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.dual_space_involution_construction
open Matrix Finset almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.lie_adjugation_intertwining.R matrix_valuation_torsion
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {n : ℕ} {L : structure_alt_jac n} {T S : Submodule ℂ (vec_2 n ℂ)} (R : weight_space_structure L T) {a y : vec_2 n ℂ} {e w M : sq_matrix n ℂ}

theorem smul_zero_is_zero (j : Fin R.m) (y : vec_2 n ℂ) : ∃ t : ℂ, t • R.z j = R.π j *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
theorem pi_k_left_eigenvalue (h : a ∈ T) (j : Fin R.m) (y : vec_2 n ℂ) : R.π j *ᵥ commutator_x L a y = R.α j a • R.π j *ᵥ y := by
  rw [commutator_x, ad_action_decomposition_via_roberts R h, mulVec_sum, sum_eq_single j (fun k _ d => ?_) (by simp)]
  · obtain ⟨t, e⟩ := smul_zero_is_zero R j y
    rw [← e, mulVec_smul, mulVec_smul, (R.existence_of_commuting_projection j).2.1]
  · obtain ⟨t, e⟩ := smul_zero_is_zero R k y
    rw [← e, mulVec_smul, mulVec_smul, (R.existence_of_commuting_projection k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem a_le_t_minus_invR_times_J_t_eq_one (j : Fin R.m) : R.α j (ad L ℂ (R.z j) *ᵥ R.z (R.star_pair_index j)) = 2 := ((R.co j).2.2 j).1.trans (by rw [(R.co j).2.1]; norm_num)
theorem all_pi_zero_implies_in_T (h : ∀ j, R.π j *ᵥ y = 0) : y ∈ T := by simpa [h] using (R.dec y).1
include R in
theorem all_transform_zero_implies_in_T (h : ∀ s ∈ T, commutator_x L s y = 0) : y ∈ T := all_pi_zero_implies_in_T R fun j => by
  have := pi_k_left_eigenvalue R (R.co j).1 j y
  rw [h _ (R.co j).1, mulVec_zero, a_le_t_minus_invR_times_J_t_eq_one] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero
theorem z_j_not_in_T (j : Fin R.m) : R.z j ∉ T := fun m => (R.existence_of_commuting_projection j).1 ((R.existence_of_commuting_projection j).2.1.symm.trans ((R.existence_of_commuting_projection j).2.2.2 _ m))
theorem row_update_single {i : Fin R.m} (h : ∀ s ∈ T, commutator_x L s y = R.α i s • y) : y = R.π i *ᵥ y := by
  have k : ∀ j, j ≠ i → R.π j *ᵥ y = 0 := fun j d => by_contra fun z => d (R.inj _ _ fun s m => smul_left_injective ℂ z
    ((pi_k_left_eigenvalue R m j y).symm.trans (by rw [h s m, mulVec_smul])))
  have := (h _ (R.co i).1).symm.trans (ad_action_decomposition_via_roberts R (R.co i).1 y)
  rw [sum_eq_single i (fun j _ d => by rw [k j d, smul_zero]) (by simp), a_le_t_minus_invR_times_J_t_eq_one] at this
  exact smul_right_injective _ two_ne_zero this
theorem P_idempotent (i : M * M = M) (c : ∀ s ∈ T, ∀ x, M *ᵥ commutator_x L s x = commutator_x L s (M *ᵥ x)) (j : Fin R.m) :
    M *ᵥ R.z j = R.z j ∨ M *ᵥ R.z j = 0 := by
  obtain ⟨t, k⟩ := smul_zero_is_zero R j (M *ᵥ R.z j)
  rw [← row_update_single R fun s m => by rw [← c s m, commutator_x, ((R.span_covers_top s m).2 j).1, mulVec_smul]] at k
  have := congrArg (M *ᵥ ·) k
  simp only [mulVec_smul, mulVec_mulVec, i] at this
  by_cases z : M *ᵥ R.z j = 0
  · exact Or.inr z
  · rw [smul_left_injective ℂ z (this.trans (one_smul _ _).symm), one_smul] at k
    exact Or.inl k.symm
include R in
theorem sup_top_implies_existence (h : a ∈ T) (t : ⨆ i : ℤ, wt L a i = ⊤) : ∃ c, bounded_representation_data L c a := by
  have k : ∀ j, ∃ k : ℤ, R.α j a = k := fun j => by_contra fun d => (R.existence_of_commuting_projection j).1 ((R.existence_of_commuting_projection j).2.1.symm.trans
    ((t.ge.trans (iSup_le fun i y m => (weight_space_projection_eigenvalue_constraint R h m j).resolve_right fun e => d ⟨i, e⟩) :
      _ ≤ LinearMap.ker (R.π j).mulVecLin) trivial))
  choose k hk using k
  refine ⟨∑ j, (k j).natAbs, top_unique fun y _ => ?_⟩
  rw [← sub_add_cancel y (∑ j, R.π j *ᵥ y)]
  refine add_mem (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by constructor <;> omega) (mem_wt_iff_eigenvalue.2 (by
    rw [(R.span_covers_top a h).1 _ (R.dec y).1, Int.cast_zero, zero_smul])))) (sum_mem fun j _ => Submodule.mem_iSup_of_mem (k j)
      (Submodule.mem_iSup_of_mem ?_ (mem_wt_iff_eigenvalue.2 ?_)))
  · have := single_le_sum (f := fun j => (k j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    constructor <;> omega
  · obtain ⟨t, e⟩ := smul_zero_is_zero R j y
    rw [← e, mulVec_smul, ((R.span_covers_top a h).2 j).1, hk, smul_comm]
theorem cube_eq_self_implies_witness (h : ad L ℂ a ^ 3 = ad L ℂ a) : bounded_representation_data L 1 a := top_unique fun y _ => by
  have k : ad L ℂ a *ᵥ ad L ℂ a *ᵥ ad L ℂ a *ᵥ y = ad L ℂ a *ᵥ y := by rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', h]
  have m : ∀ (i : ℤ) x, |i| ≤ 1 → ad L ℂ a *ᵥ x = (i : ℂ) • x → x ∈ ⨆ i ∈ Set.Icc (-(1 : ℕ) : ℤ) (1 : ℕ), wt L a i := fun i x p q =>
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (abs_le.1 p) (mem_wt_iff_eigenvalue.2 q))
  rw [show y = (y - ad L ℂ a *ᵥ ad L ℂ a *ᵥ y) + (2 : ℂ)⁻¹ • ((ad L ℂ a *ᵥ ad L ℂ a *ᵥ y + ad L ℂ a *ᵥ y) +
    (ad L ℂ a *ᵥ ad L ℂ a *ᵥ y - ad L ℂ a *ᵥ y)) by module]
  exact add_mem (m 0 _ (by simp) (by rw [mulVec_sub, k]; simp)) (Submodule.smul_mem _ _ (add_mem
    (m 1 _ (by simp) (by rw [mulVec_add, k, add_comm, Int.cast_one, one_smul]))
    (m (-1) _ (by simp) (by rw [mulVec_sub, k, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub]))))
theorem lift_map_ring_equiv_compat {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a b : vec_2 n ℂ) : fixed_subfield_def L (k.1 *ᵥ a) b = fixed_subfield_def L a (k⁻¹.1 *ᵥ b) := adjoint_characterization.1 (by
  rw [← parabolic_automorphism_structure.transpose_relation (show parabolic_automorphism_structure L k.1 from g.1.1) k.mul_inv, mul_assoc _ k.1, k.mul_inv, mul_one, parabolic_automorphism_structure.transpose_relation (show parabolic_automorphism_structure L k.1 from g.1.1) k.mul_inv]) a b
theorem involution_commutes_with_maps (s : bounded_sum_inductive L S) (i : ∀ a, w *ᵥ w *ᵥ a = a) (o : ∀ a b, fixed_subfield_def L (w *ᵥ a) b = fixed_subfield_def L a (w *ᵥ b)) {f : vec_2 n ℂ →+ vec_2 n ℂ}
    {f' : vec_2 n ℂ → vec_2 n ℂ} (k : ∀ a b, fixed_subfield_def L a (f' b) = 0 → fixed_subfield_def L (f a) b = 0) (p : ∀ b, w *ᵥ b = b → w *ᵥ f b = f b)
    (p' : ∀ b, w *ᵥ b = b → w *ᵥ f' b = f' b) (a : vec_2 n ℂ) : w *ᵥ f a = f (w *ᵥ a) := by
  have q : ∀ b, w *ᵥ (b + w *ᵥ b) = b + w *ᵥ b := fun b => by rw [mulVec_add, i, add_comm]
  have h1 := p _ (q a)
  have h2 : f (a - w *ᵥ a) + w *ᵥ f (a - w *ᵥ a) = 0 := s.Q_to_B fun b => by
    have := k (a - w *ᵥ a) (b + w *ᵥ b) ((sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((o a _).trans (by rw [p' _ (q b)])).symm))
    rwa [fixed_subfield_def, add_dotProduct, show (w *ᵥ _) ⬝ᵥ _ = _ from o _ b, ← dotProduct_add, ← mulVec_add]
  rw [map_add, mulVec_add] at h1
  rw [map_sub, mulVec_sub] at h2
  linear_combination (norm := module) (2 : ℂ)⁻¹ • (h1 + h2)
theorem valuation_comap_le (h : idempotent_projection_properties L S e) (s : bounded_sum_inductive L S) {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a0 : a ≠ 0) (a1 : e *ᵥ a = a) (f : k.1 *ᵥ a = a)
    (m : ∀ x b, e *ᵥ b = b → e *ᵥ commutator_x L (k.1 *ᵥ e *ᵥ x) b = commutator_x L (k.1 *ᵥ e *ᵥ x) b) (b : vec_2 n ℂ) :
    e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b :=
  h.min (LinearMap.eqLocus (e.mulVecLin ∘ₗ k.1.mulVecLin) k.1.mulVecLin) (fun x u b v r => by
    change e *ᵥ k.1 *ᵥ _ = k.1 *ᵥ _
    rw [h.multiplicative_action_instance s (s.sub x u) r, commutator_x, parabolic_automorphism_structure.commutator_x (show parabolic_automorphism_structure L k.1 from g.1.1)]
    exact m x _ v) a (by change e *ᵥ k.1 *ᵥ a = k.1 *ᵥ a; rw [f, a1]) a1 a0 b
theorem kernel_span_over_complex {m m' : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {B : Matrix (Fin m') (Fin n) ℚ} (h : ∀ b, A *ᵥ b = 0 → B *ᵥ b = 0)
    (k : map_ofReal_formula A *ᵥ y = 0) : map_ofReal_formula B *ᵥ y = 0 :=
  map_le_map_mulVecLin (W := LinearMap.ker A.mulVecLin) (V := ⊥) (fun b m => (rational_matrix_complexification_compat B b).trans (by rw [h b m, map_zero])) y
    (lie_algebra_galois_descent.2 fun φ => funext fun i => by
      simpa [map_ofReal_formula, mulVec, dotProduct, map_sum, ← Rat.smul_def] using congrArg φ (congrFun k i))
theorem omega_in_span_of_W {D : data_bundle_almost_complex_lattice_automorphic} {ω : sq_matrix D.n ℂ} (h : ω ∈ exists_commute D.L ℂ) : ω ∈ Submodule.span ℂ (map_ofReal_formula '' W.commutant_of_lie_element D) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  rw [show ω = ∑ b ∈ univ.biUnion fun p : _ × _ => (B.repr (ω p.1 p.2)).support, B b • map_ofReal_formula (ω.map (B.coord b)) from ext fun i j => by
    rw [← B.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (subset_biUnion_of_mem (fun p : _ × _ => (B.repr (ω p.1 p.2)).support) (mem_univ (i, j))) _ (by simp), Matrix.sum_apply]
    exact sum_congr rfl fun b _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun x => ext fun i j => ?_, rfl⟩)
  have := congrArg (B.coord b) (congrFun₂ (h (rational_to_complex_matrix_embedding _ x)) i j)
  simp only [ad_rational_lift, mul_apply, map_apply, map_sum, ← Algebra.smul_def, mul_comm (ω _ _), map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (B.coord b _)] using this

end almost_complex_lattice_automorphic.weight_decomposition_proximity.dual_space_involution_construction
