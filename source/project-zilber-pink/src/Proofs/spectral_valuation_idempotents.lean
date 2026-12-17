import Proofs.commuting_matrix_nilpotency
import Proofs.lie_algebra_nilpotency
import Proofs.projection_adjoint_action

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.lie_adjugation_intertwining.R almost_complex_lattice_automorphic.weight_decomposition_proximity
open Algebra (adjoin commute_of_mem_adjoin_self)
open lie_adjugation_intertwining (is_symplectic_form closure_transfer_across_spans)
variable {n : ℕ} {L : structure_alt_jac n} {e : sq_matrix n ℂ} {S T : is_symplectic_form n ℂ} {s t : vec_2 n ℂ} (R : weight_space_structure L T)

theorem matrix_eq_of_agree_on_basis {κ : Type} {M N : Matrix κ (Fin n) ℂ} (a : ∀ t ∈ T, M *ᵥ t = N *ᵥ t) (b : ∀ i, M *ᵥ R.z i = N *ᵥ R.z i) : M = N := by
  refine ext_iff_mulVec.2 fun y => ?_
  rw [← sub_add_cancel y (∑ i, R.π i *ᵥ y), mulVec_add, mulVec_add, a _ (R.dec y).1, mulVec_sum, mulVec_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (pi_k_image_is_scalar_z R i y).elim fun c k => by rw [k, mulVec_smul, mulVec_smul, b])
theorem projection_orthogonality_spectral_bounds_and_nilpotency (f : Fin R.m → ℂ) : (∀ t ∈ T, (∑ i, f i • R.π i) *ᵥ t = 0) ∧ ∀ j, (∑ i, f i • R.π i) *ᵥ R.z j = f j • R.z j := by
  exact ⟨fun t m => by simp [sum_mulVec, smul_mulVec, pi_k_annihilates_T R _ m], fun j => by simp [sum_mulVec, smul_mulVec, pi_k_acts_on_z_j]⟩
theorem inner_product_via_coefficients (p : s ∈ T) (q : t ∈ T) : fixed_subfield_def L s t = ∑ i, R.α i s * R.α i t := by
  have k : ∀ i, (R.π i).trace = 1 := fun i => by
    choose φ h using fun j => pi_k_image_is_scalar_z R i (Pi.single j 1)
    have e : ∀ a j, R.π i a j = φ j * R.z i a := fun a j => by simpa using congrFun (h j) a
    obtain ⟨a, z : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (z_i_nonzero R i)
    refine mul_right_cancel₀ z (.trans ?_ ((congrFun (R.existence_of_commuting_projection i).2.1 a).trans (one_mul _).symm))
    simp only [trace, diag_apply, mulVec, dotProduct, e, Finset.sum_mul, mul_right_comm]
  rw [fixed_subfield_def, ad_trace_bilinear_form, matrix_eq_of_agree_on_basis R (M := ad L ℂ s * ad L ℂ t) (N := ∑ i, (R.α i s * R.α i t) • R.π i) (fun y m => by
    rw [← mulVec_mulVec, (R.span_covers_top t q).1 y m, mulVec_zero, (projection_orthogonality_spectral_bounds_and_nilpotency R _).1 y m]) fun j => by
    rw [← mulVec_mulVec, ((R.span_covers_top t q).2 j).1, mulVec_smul, ((R.span_covers_top s p).2 j).1, smul_smul, mul_comm,
      (projection_orthogonality_spectral_bounds_and_nilpotency R fun i => R.α i s * R.α i t).2]]
  simp [trace_sum, k]
theorem m_leq_D_n : R.m ≤ n := by
  have : LinearIndependent ℂ R.z := Fintype.linearIndependent_iff.2 fun g h i => by
    simpa [mulVec_sum, mulVec_smul, pi_k_acts_on_z_j, z_i_nonzero R i] using congrArg (R.π i *ᵥ ·) h
  simpa using this.fintype_card_le_finrank
theorem ite_choice (p : s ∈ T) (ψ : ℂ → ℂ) (h : ψ 0 = 0) (k : ∀ μ, ψ μ * ψ μ = ψ μ) : ∑ i, ψ (R.α i s) • R.π i ∈ adjoin ℂ {ad L ℂ s} ∧
    (∑ i, ψ (R.α i s) • R.π i) * ∑ i, ψ (R.α i s) • R.π i = ∑ i, ψ (R.α i s) • R.π i := by
  obtain ⟨M, m, a⟩ := normalizer_element_has_weight (ad L ℂ s) ψ
  obtain ⟨b, c⟩ := projection_orthogonality_spectral_bounds_and_nilpotency R fun i => ψ (R.α i s)
  exact ⟨Set.mem_of_eq_of_mem (matrix_eq_of_agree_on_basis R (fun t q => by rw [b t q, a 0 t (((R.span_covers_top s p).1 t q).trans (zero_smul ℂ t).symm), h, zero_smul])
    fun j => (c j).trans (a _ _ ((R.span_covers_top s p).2 j).1).symm) m, matrix_eq_of_agree_on_basis R (fun t q => by rw [← mulVec_mulVec, b t q, mulVec_zero])
      fun j => by rw [← mulVec_mulVec, c, mulVec_smul, c, smul_smul, k]⟩

section
variable {v : Val ℂ} {ι κ μ : Type}
theorem gamma_in_level3_implies (k : ℤ) : v.ν k ≤ 1 := by
  exact intCast_mem (⟨⟨⟨⟨{x | v.ν x ≤ 1}, fun a b => (map_mul v.ν _ _).trans_le (mul_le_one₀ a (v.ν.nonneg _) b)⟩, v.ν.map_one.le⟩,
    fun a b => (v.le_add_dup _ _).trans (max_le a b), v.ν.map_zero.trans_le zero_le_one⟩, fun a => (v.ν.map_neg _).trans_le a⟩ : Subring ℂ) k
theorem scalar_mul_preserves_valuation {A : Matrix ι κ ℂ} (a : lifting_condition_integrality_embedding_bounded v 1 A) (k : ℤ) : lifting_condition_integrality_embedding_bounded v 1 ((k : ℂ) • A) := by
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_one₀ (gamma_in_level3_implies k) (v.ν.nonneg _) (a i j))
theorem homogenize_with_none [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : lifting_condition_integrality_embedding_bounded v 1 A) (b : lifting_condition_integrality_embedding_bounded v 1 B) : lifting_condition_integrality_embedding_bounded v 1 (A * B) := by
  exact one_mul (1 : ℝ) ▸ a.mul b zero_le_one zero_le_one
theorem matrix_block_embedding {d : ℕ} {i : Fin R.m} (h : idempotent_valuation_condition v d (adjoin ℂ {ad L ℂ (R.c i)})) (l : Fin n) :
    v.ν (d * fixed_subfield_def L (R.c i) (Pi.single l 1)) ≤ 1 := by
  classical
  have p := c_i_in_T R i
  have e : ad L ℂ (R.c i) = ∑ k ∈ (Finset.univ.image (R.A i)).erase 0, (k : ℂ) •
      ∑ j, (if R.α j (R.c i) = k then 1 else 0 : ℂ) • R.π j := matrix_eq_of_agree_on_basis R (fun t q => by
    rw [sum_mulVec]
    simp only [(R.span_covers_top _ p).1 t q, smul_mulVec, (projection_orthogonality_spectral_bounds_and_nilpotency R _).1 t q, smul_zero, Finset.sum_const_zero])
    fun j => by
      rw [sum_mulVec]
      simp only [((R.span_covers_top _ p).2 j).1, smul_mulVec, (projection_orthogonality_spectral_bounds_and_nilpotency R _).2, alpha_c_equals_A_weight_decomposition_proximity, Int.cast_inj]
      by_cases z : R.A i j = 0 <;> simp [z]
  rw [fixed_subfield_def, ad_trace_bilinear_form, ← smul_eq_mul, ← trace_smul, ← smul_mul_assoc]
  refine sum_bounded_by _ zero_le_one fun a _ => homogenize_with_none (fun a b => ?_) (fun a b => ?_) a a
  · rw [e, Finset.smul_sum, Matrix.sum_apply]
    refine sum_bounded_by _ zero_le_one fun k m => ?_
    obtain ⟨x, y⟩ := ite_choice R p (fun μ => if μ = k then 1 else 0) (if_neg (Int.cast_ne_zero.2 (Finset.ne_of_mem_erase m)).symm)
      fun μ => by split_ifs <;> simp
    rw [smul_comm]
    exact scalar_mul_preserves_valuation (h _ x y) k a b
  · rw [show ad L ℂ (Pi.single l 1) a b = (L.c l a b : ℤ) by simp [ad, Pi.single_apply]]
    exact gamma_in_level3_implies _

variable (σ : bounded_sum_inductive L S) (perm_cond_apply : good_pair_structure_good_pair_approximation L e S) (z : ∀ b, (∀ t ∈ S ⊓ T, ad L ℂ t *ᵥ b = 0) → b ∈ S ⊔ differential_matrix_data L S)
include σ perm_cond_apply
theorem e_map_i_idempotent (m : s ∈ differential_matrix_data L S) : e *ᵥ s = 0 := by
  exact σ.Q_to_B fun y => (perm_cond_apply.2.1 s y).trans (σ.affine_transform s (mem_joint_ker_iff.1 m) _ (perm_cond_apply.le y))
theorem adjoin_matrix : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a := by
  exact fun a h => perm_cond_apply.mapped_G_satisfies_condition σ (σ.sub a (perm_cond_apply.lift_zero_mem.2 h))
include z R
theorem e_commutes_with_adjoin_T : ∀ t ∈ T, ad L ℂ t * e = e * ad L ℂ t := by
  intro t m
  obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (z t fun u k => (R.span_covers_top u k.2).1 t m)
  exact perm_cond_apply.mapped_G_satisfies_condition σ fun w k => by rw [ad_additive_adjoint_structure_constants, add_mulVec, ad_orthogonal_symmetric (mem_joint_ker_iff.1 q w k), add_zero]; exact σ.sub y p w k
theorem t_pow_r_eq : ∃ s ∈ S ⊓ T, ∃ ρ ∈ adjoin ℂ {ad L ℂ s}, ρ * ρ = ρ ∧ (∀ t ∈ T, ρ *ᵥ t = 0) ∧ ∀ j, ρ *ᵥ R.z j = e *ᵥ R.z j := by
  classical
  have c : ∀ i, e *ᵥ R.z i = R.z i → R.c i ∈ S ⊓ T := fun i h => ⟨perm_cond_apply.lift_zero_mem.2 (e_fixes_coroot R perm_cond_apply.1 (adjoin_matrix σ perm_cond_apply) (e_commutes_with_adjoin_T R σ perm_cond_apply z) h), c_i_in_T R i⟩
  obtain ⟨s, m, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (S ⊓ T)
    (fun p : {i // e *ᵥ R.z i = R.z i} × Option {j // e *ᵥ R.z j = 0} => R.α p.1 - p.2.elim 0 fun j => R.α j) (by
      rintro ⟨⟨i, h⟩, _ | ⟨j, k⟩⟩
      · exact ⟨_, c i h, by simp [alpha_at_c_equals_two]⟩
      by_contra q
      replace q : ∀ t ∈ S ⊓ T, R.α i t = R.α j t := fun t m => by_contra fun u => q ⟨t, m, sub_ne_zero.2 u⟩
      have f := e_fixes_dual_z R perm_cond_apply.1 (adjoin_matrix σ perm_cond_apply) (e_commutes_with_adjoin_T R σ perm_cond_apply z) h
      obtain ⟨y, p, w, o, u⟩ := Submodule.mem_sup.1 (z (ad L ℂ (R.z (R.star_pair_index i)) *ᵥ R.z j) fun t m => by
        rw [twisted_discriminant, ((R.span_covers_top t m.2).2 _).1, ((R.span_covers_top t m.2).2 _).1, ((R.span_covers_top t m.2).2 _).2, q t m, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul,
          neg_smul, neg_add_cancel])
      have := congrArg (e *ᵥ ·) u
      simp only [mulVec_add, e_map_i_idempotent σ perm_cond_apply o, perm_cond_apply.lift_zero_mem.1 p, ← commuting_matrices_matVec (adjoin_matrix σ perm_cond_apply _ f), k, mulVec_zero, add_zero] at this
      rw [this, zero_add] at u
      refine sl2_no_nilpotent_F_eigenvector (sl2_triple_commutation_relations R i).1 (sl2_triple_commutation_relations R i).2.1 (z_i_nonzero R j) 2 (by rw [((R.span_covers_top _ (c_i_in_T R i)).2 j).1, ← q _ (c i h), alpha_at_c_equals_two])
        (trace_form_separates_points σ (u ▸ o) fun x r => by rw [fixed_subfield_def, ad_skew_orthogonality, mem_joint_ker_iff.1 r _ (perm_cond_apply.lift_zero_mem.2 f), mulVec_zero, dotProduct_zero, neg_zero]) fun l => ?_
      norm_cast
      positivity)
  obtain ⟨x, y⟩ := ite_choice R m.2 (fun μ => if ∃ i, e *ᵥ R.z i = R.z i ∧ R.α i s = μ then 1 else 0)
    (if_neg fun ⟨i, p, q⟩ => h (⟨i, p⟩, none) ((sub_zero _).trans q)) fun μ => by split_ifs <;> simp
  refine ⟨s, m, _, x, y, (projection_orthogonality_spectral_bounds_and_nilpotency R _).1, fun j => ((projection_orthogonality_spectral_bounds_and_nilpotency R _).2 j).trans ?_⟩
  obtain k | k := idempotent_eacts_on_z_as_zero_or_one R perm_cond_apply.1 (e_commutes_with_adjoin_T R σ perm_cond_apply z) j
  · rw [if_pos ⟨j, k, rfl⟩, one_smul, k]
  · rw [if_neg fun ⟨i, p, q⟩ => h (⟨i, p⟩, some ⟨j, k⟩) (sub_eq_zero.2 q), zero_smul, k]
theorem mem_open_map_mul (m : s ∈ S ⊓ T) (h : ∀ i, e *ᵥ R.z i = R.z i → fixed_subfield_def L (R.c i) s = 0) : s = 0 := by
  have k : ∀ i, ∀ t ∈ T, fixed_subfield_def L (R.c i) t = R.α i t * fixed_subfield_def L (R.z (R.star_pair_index i)) (R.z i) := fun i t p => by
    rw [fixed_subfield_def, weight_space_structure.c, ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, ((R.span_covers_top t p).2 i).1, mulVec_neg, dotProduct_neg, neg_neg, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have : ad L ℂ s * e = 0 := matrix_eq_of_agree_on_basis R (fun t p => by
    rw [← mulVec_mulVec, (R.span_covers_top s m.2).1 _ (e_maps_T_to_T R (e_commutes_with_adjoin_T R σ perm_cond_apply z) p), zero_mulVec]) fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      obtain q | q := idempotent_eacts_on_z_as_zero_or_one R perm_cond_apply.1 (e_commutes_with_adjoin_T R σ perm_cond_apply z) i
      · rw [q, ((R.span_covers_top s m.2).2 i).1, (mul_eq_zero.1 ((k i s m.2).symm.trans (h i q))).resolve_right fun u => ?_, zero_smul]
        have := (inner_product_via_coefficients R (c_i_in_T R i) (c_i_in_T R i)).symm.trans (k i _ (c_i_in_T R i))
        simp only [u, mul_zero, alpha_c_equals_A_weight_decomposition_proximity] at this
        norm_cast at this
        simpa [matrix_diagonal_entry_equals_two] using (Finset.sum_mul_self_eq_zero_iff _ _).1 this i (Finset.mem_univ i)
      · rw [q, mulVec_zero]
  exact σ.bilinear_form_nondegenerate_on_S m.1 (σ.affine_transform s fun a p => ad_orthogonal_symmetric (by rw [← perm_cond_apply.lift_zero_mem.1 p, mulVec_mulVec, this, zero_mulVec]))
theorem scaled_e_is {d : ℕ} (h : ∀ t ∈ S ⊓ T, idempotent_valuation_condition v d (adjoin ℂ {ad L ℂ t})) :
    lifting_condition_integrality_embedding_bounded v 1 ((((n.factorial * (n * (n * n) + 1) ^ n).factorial * (transpose_relation L ℤ).det.natAbs * d ^ 2 : ℕ) : ℂ) • e) := by
  classical
  obtain ⟨s, m, ρ, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := t_pow_r_eq R σ perm_cond_apply z
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℂ fun i : {i // e *ᵥ R.z i = R.z i} => R.c i
  have := Fintype.ofInjective a a1
  have cs : ∀ p, R.c (a p) ∈ S ⊓ T := fun p => ⟨perm_cond_apply.lift_zero_mem.2 (e_fixes_coroot R perm_cond_apply.1 (adjoin_matrix σ perm_cond_apply) (e_commutes_with_adjoin_T R σ perm_cond_apply z) (a p).2), c_i_in_T R _⟩
  obtain ⟨G, g⟩ : ∃ G : Matrix κ κ ℤ, ∀ p q, G p q = ∑ j, R.A (a p) j * R.A (a q) j := ⟨of _, fun _ _ => rfl⟩
  obtain ⟨H, h1, h2⟩ : ∃ H : Matrix κ (Fin n) ℂ, (∀ u, Hᵀ *ᵥ u = ∑ p, u p • R.c (a p)) ∧
      ∀ x p, ((H * transpose_relation L ℂ) *ᵥ x) p = fixed_subfield_def L (R.c (a p)) x := ⟨of fun p => R.c (a p), fun u => funext fun l => by
    simp [mulVec, dotProduct, mul_comm], fun x p => congrFun (mulVec_mulVec x _ _).symm p⟩
  have h3 : ∀ u, (H * transpose_relation L ℂ) *ᵥ Hᵀ *ᵥ u = (Int.castRingHom ℂ).mapMatrix G *ᵥ u := fun u => funext fun p => by
    simp only [h2, h1, fixed_subfield_def, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, inner_product_via_coefficients R (cs _).2 (cs _).2, alpha_c_equals_A_weight_decomposition_proximity]
    simp [mulVec, dotProduct, g, mul_comm]
  have h4 : ∀ u, Hᵀ *ᵥ u ∈ S ⊓ T := fun u => h1 u ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (cs p)
  have k : ∀ w ∈ S ⊓ T, (H * transpose_relation L ℂ) *ᵥ w = 0 → w = 0 := fun w p q => mem_open_map_mul R σ perm_cond_apply z p fun i o =>
    (Submodule.span_le (p := LinearMap.ker ((kappa_abs_sum L).flip w))).2 (Set.range_subset_iff.2 fun l => (h2 w l).symm.trans (congrFun q l))
      (a2.ge (Submodule.subset_span ⟨⟨i, o⟩, rfl⟩))
  have g_at_base : G.det ≠ 0 := fun q => by
    obtain ⟨u, u0, u1⟩ := exists_mulVec_eq_zero_iff.2 (((Int.castRingHom ℂ).map_det G).symm.trans (by rw [q, map_zero]))
    exact u0 (funext (Fintype.linearIndependent_iff.1 a3 u ((h1 u).symm.trans (k _ (h4 u) ((h3 u).trans u1)))))
  have id : (G.det : ℂ) • e = (G.det : ℂ) • ρ + Hᵀ * ((Int.castRingHom ℂ).mapMatrix G.adjugate * (H * transpose_relation L ℂ)) := matrix_eq_of_agree_on_basis R (fun t p => by
    rw [add_mulVec, smul_mulVec, smul_mulVec, minimum_exponential_sum_implies_zero_derivative t p, smul_zero, zero_add, ← mulVec_mulVec, ← sub_eq_zero]
    refine k _ (sub_mem (Submodule.smul_mem _ _ ⟨perm_cond_apply.le t, e_maps_T_to_T R (e_commutes_with_adjoin_T R σ perm_cond_apply z) p⟩) (h4 _)) ?_
    rw [mulVec_sub, h3, mulVec_mulVec, ← Matrix.mul_assoc, ← map_mul, mul_adjugate, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ,
      Matrix.smul_mul, Matrix.one_mul, smul_mulVec, mulVec_smul, sub_eq_zero]
    exact congrArg _ (funext fun q => by rw [h2, h2, ← perm_cond_apply.2.1, perm_cond_apply.lift_zero_mem.1 (cs q).1])) fun j => by
      rw [add_mulVec, smul_mulVec, smul_mulVec, fin24_to_fin4_integer_table, ← mulVec_mulVec, ← mulVec_mulVec, show (H * transpose_relation L ℂ) *ᵥ R.z j = 0 from
        funext fun q => (h2 _ q).trans (mul_left_cancel₀ two_ne_zero (by
          rw [← alpha_at_c_equals_two R j, ← smul_eq_mul, fixed_subfield_def, ← dotProduct_smul, ← mulVec_smul, ← ((R.span_covers_top _ (c_i_in_T R j)).2 j).1, ← neg_inj,
            ← ad_skew_orthogonality, (R.span_covers_top _ (c_i_in_T R j)).1 _ (cs q).2]
          simp)), mulVec_zero, mulVec_zero, add_zero]
  have y : lifting_condition_integrality_embedding_bounded v 1 ((d : ℂ) • (H * transpose_relation L ℂ)) := fun p l => by
    simpa [← h2] using matrix_block_embedding R (h _ (cs p)) l
  obtain ⟨q, hq⟩ : G.det * (transpose_relation L ℤ).det ∣ ((n.factorial * (n * (n * n) + 1) ^ n).factorial * (transpose_relation L ℤ).det.natAbs : ℕ) := by
    rw [Nat.cast_mul]
    refine mul_dvd_mul (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 g_at_base) ?_)))
      (Int.dvd_natAbs.2 dvd_rfl)
    have c : Fintype.card κ ≤ n := a3.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ)
    have := det_le (A := G) (abv := AbsoluteValue.abs) (x := (n * (n * n) + 1 : ℕ)) fun p q => by
      rw [g]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ (n * n : ℤ) fun j _ => (abs_mul _ _).trans_le
        (mul_le_mul ((R.co _).2.2 j).2 ((R.co _).2.2 j).2 (abs_nonneg _) n.cast_nonneg))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right _ (m_leq_D_n R)).trans (Nat.le_succ _)
    rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, nsmul_eq_mul] at this
    exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul (Nat.factorial_le c) (Nat.pow_le_pow_right (Nat.succ_pos _) c))
  have u : (Int.castRingHom ℂ).mapMatrix (transpose_relation L ℤ).adjugate * (H * transpose_relation L ℂ)ᵀ = ((transpose_relation L ℤ).det : ℂ) • Hᵀ := by
    rw [transpose_mul, show (transpose_relation L ℂ)ᵀ = (Int.castRingHom ℂ).mapMatrix (transpose_relation L ℤ) from matrix_bilinear_form_injective fun a b => by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dot_product_symmetry]; rfl, ← Matrix.mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ, Matrix.smul_mul, Matrix.one_mul]
  convert scalar_mul_preserves_valuation ((scalar_mul_preserves_valuation (h s m ρ r1 r2) (G.det * (transpose_relation L ℤ).det * d)).add (homogenize_with_none (homogenize_with_none (A := (Int.castRingHom ℂ).mapMatrix (transpose_relation L ℤ).adjugate)
    (B := ((d : ℂ) • (H * transpose_relation L ℂ))ᵀ) (fun _ _ => gamma_in_level3_implies _) fun i j => y j i) (homogenize_with_none (A := (Int.castRingHom ℂ).mapMatrix G.adjugate)
      (fun _ _ => gamma_in_level3_implies _) y))) q using 1
  rw [Nat.cast_mul, ← Int.cast_natCast, hq, transpose_smul, Matrix.mul_smul, u, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, ← sub_eq_iff_eq_add'.2 id]
  push_cast
  module
end

theorem existence_of_commuting_projection (field_descent_valuation_3 : F.field_descent_valuation) : algebraic_structure_statement := by
  refine fun D => ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (transpose_relation D.L ℤ).det.natAbs, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => M_nonsingular (R := ℚ) D.mem ((Int.cast_det (transpose_relation D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P sc_inv_lam_pow_c over_morphism_component_properties t_is_divisible_by_p id p => ?_⟩
  obtain ⟨integer_matrix_one, total_scale⟩ := main_result_from_hypothesis_spectral_bounds_and_nilpotency field_descent_valuation_3 D U y a sc_inv_lam_pow_c over_morphism_component_properties t_is_divisible_by_p
  have σ := separable_poly_implies_diagonalizable sc_inv_lam_pow_c.1 ((field_descent_valuation_3 D _ y).2 sc_inv_lam_pow_c).2.1.ge
  obtain ⟨e, perm_cond_apply : good_pair_structure_good_pair_approximation D.L e _⟩ := proj (M := cons_bit (closure_transfer_across_spans D U)) fun w => σ.bilinear_form_nondegenerate_on_S
  obtain ⟨T, t1, t2⟩ := ad_kernel_isotropic_subspace D.mem (separable_minpoly_implies_diagonalizable t_is_divisible_by_p.2.1)
  obtain ⟨R⟩ := nonempty_invariant_subspace_claim _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := scaled_e_is R σ perm_cond_apply (fun b h => sup_le_sup inf_le_left joint_ker_compatible_with_derivation.le (total_scale b fun s m => h s ⟨m.1, t2 (mem_ad_stabilizer_iff.2 fun t q =>
    Set.mem_of_eq_of_mem (integer_matrix_one t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (t_is_divisible_by_p.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, fixed_subfield_def D.L (rational_to_complex_matrix_embedding _ a) (rational_to_complex_matrix_embedding _ b) = (a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [rational_to_complex_matrix_embedding, transpose_relation, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.bilinear_form_nondegenerate_on_S (sub_mem (Submodule.smul_mem _ (N : ℂ) (perm_cond_apply.le (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat (Pi.single j 1))))) (set_Q_membership p1))
      ((span_le_iff (S := LinearMap.ker (kappa_abs_sum D.L _))).2 fun x m => show fixed_subfield_def D.L _ _ = 0 by
        rw [← perm_cond_apply.lift_zero_mem.1 (set_Q_membership p1), ← mulVec_smul, ← mulVec_sub, perm_cond_apply.2.1, perm_cond_apply.lift_zero_mem.1 (set_Q_membership m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [rational_to_complex_matrix_embedding, cast_vec_int_to_rat, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))

theorem P_idempotent (B : sq_matrix n ℂ) (ψ : ℂ → ℂ) (h : ∀ μ, ψ μ = 0 ∨ ψ μ = 1) : ∃ π ∈ adjoin ℂ {B}, π * π = π ∧ local_chart_independence_structure B π ψ := by
  obtain ⟨M, m, a⟩ := normalizer_element_has_weight B ψ
  have c := (commute_of_mem_adjoin_self m).symm
  obtain ⟨k, hk⟩ := nilpotent_lower_central_series (A := M - M ^ 2) fun μ t => by
    obtain ⟨w, w_is_grade_zero, p, χ, q⟩ := simultaneous_eigenvector_of_commuting_matrices (c.sub_left (c.pow_left 2)) t
    rw [sub_mulVec, pow_two, ← mulVec_mulVec, a χ w q, mulVec_smul, a χ w q] at p
    rcases h χ with r | r <;> simpa [r, w_is_grade_zero] using p.symm
  refine ⟨_, adjoin_transitive m (Polynomial.aeval_mem_adjoin_singleton ℂ (p := 1 - (1 - .X ^ (k + 1)) ^ (k + 1)) M), ?_, fun μ w q =>
    (aeval_eigenvalue_map M _ _ w (a μ w q)).trans (by rcases h μ with r | r <;> simp [r])⟩
  simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
  exact isIdempotentElem_one_sub_one_sub_pow_pow M _ (by rw [pow_succ, hk, zero_mul])
theorem bounded_existence_with_order : idempotent_transfer_lemma := by
  classical
  intro n n' L L' T R e e' ψ δ 𝒜 _ ⟨⟨e1, _, e2, _⟩, _, p1, _, p2⟩ h hm π m i
  obtain ⟨f, hf⟩ := adjoin_element_has_eigenvalue_map_exists m
  have c := fun s k => (h s k).1
  choose χ hχ using fun j => eigenvector_is_scalar_z R j (y := δ *ᵥ R.z j) fun s k => by
    conv_lhs => rw [← (h s k).2.1, ← parabolic_automorphism_structure.commutator_x hm, ((R.span_covers_top s k).2 j).1, mulVec_smul]
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists T
    (fun p : {p : Fin R.m × Option (Fin R.m) // p.2 ≠ some p.1} => R.α p.1.1 - p.1.2.elim 0 R.α) (by
      rintro ⟨⟨j, _ | l⟩, k⟩
      · simpa using alpha_nonzero_on_T R j
      · simpa [sub_ne_zero] using alpha_separates_indices R j l fun q => k (congrArg _ q.symm))
  have q : ψ * ad L ℂ b = ad L' ℂ (ψ *ᵥ b) * ψ := by
    conv_lhs => rw [← p1, Matrix.mul_assoc, ← c b bound_iterated, show ad L ℂ b * e = ad L ℂ (e *ᵥ b) * e from matrix_eq_of_agree_on_basis R (fun t k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (R.span_covers_top b bound_iterated).1 _ (e_maps_T_to_T R c k), (R.span_covers_top _ (e_maps_T_to_T R c bound_iterated)).1 _ (e_maps_T_to_T R c k)]) fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        obtain k | k := idempotent_eacts_on_z_as_zero_or_one R e1 c j
        · rw [k, ((R.span_covers_top b bound_iterated).2 j).1, ((R.span_covers_top _ (e_maps_T_to_T R c bound_iterated)).2 j).1, alpha_invariant_under_e R e2 c k bound_iterated]
        · rw [k, mulVec_zero, mulVec_zero], ← Matrix.mul_assoc, p2, Matrix.mul_assoc, p1]
  obtain ⟨π', a1, a2, a3⟩ := P_idempotent (ad L' ℂ (ψ *ᵥ b)) (fun μ => if μ = 0 ∧ f 1 = 1 ∨ ∃ j, R.α j b = μ ∧ f (χ j) = 1 then 1 else 0)
    fun μ => by split_ifs <;> simp
  have k : ∀ (μ ν : ℂ) w, ad L ℂ b *ᵥ w = μ • w → δ *ᵥ w = ν • w → ((μ = 0 ∧ f 1 = 1 ∨ ∃ j, R.α j b = μ ∧ f (χ j) = 1) ↔ f ν = 1) →
      (ψ * π) *ᵥ w = (π' * ψ) *ᵥ w := fun μ ν w x y o => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a3 μ _ (by rw [mulVec_mulVec, ← q, ← mulVec_mulVec, x, mulVec_smul]), ← mulVec_smul]
    simp only [o]
    split_ifs with u
    · rw [hf ν w y, u]
    · refine congrArg _ (((smul_eq_zero.1 (?_ : (f ν - 1) • π *ᵥ w = 0)).resolve_left (sub_ne_zero.2 u)).trans (zero_smul _ _).symm)
      rw [sub_smul, one_smul, ← mulVec_smul, ← hf ν w y, mulVec_mulVec, i, sub_self]
  refine ⟨π', Algebra.adjoin_le (Set.singleton_subset_iff.2 (h b bound_iterated).2.2) a1, a2, matrix_eq_of_agree_on_basis R (fun t o => k 0 1 t
    (((R.span_covers_top b bound_iterated).1 t o).trans (zero_smul ℂ t).symm) ((h t o).2.1.trans (one_smul ℂ t).symm) ⟨fun u => u.elim And.right
      fun ⟨j, x, _⟩ => (k_leq_R_bound ⟨(j, none), nofun⟩ ((sub_zero _).trans x)).elim, fun u => .inl ⟨rfl, u⟩⟩) fun j => k _ _ _
    ((R.span_covers_top b bound_iterated).2 j).1 (hχ j) ⟨fun u => u.elim (fun x => (k_leq_R_bound ⟨(j, none), nofun⟩ ((sub_zero _).trans x.1)).elim) fun ⟨l, x, y⟩ =>
      by_contra fun r => k_leq_R_bound ⟨(l, some j), fun t => r (Option.some.inj t ▸ y)⟩ (sub_eq_zero.2 x), fun u => .inr ⟨j, rfl, u⟩⟩⟩

end almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
