module
public import Proofs.submodule_reduction_mod_p
public import Proofs.basis_matrix_lift_properties
public import Proofs.embeddings_frobenius_kernel

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes}

theorem _root_.additive_combinatorics_sieve.Field.scalar_matrix_map_le_self_field_ext_galois_submodule {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4 R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : R) (A : M.Sub ι) : A.map (c • (1 : Matrix ι ι R)) ≤ A := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe]
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_vec_mul_smul, gl_rep_one]
  exact A.1.smul_mem c hx

theorem matrix_map_ring_hom_commute (ι : 𝓞 L →+* algebraic_closure_zmod P) (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * basis_ring_hom_matrix h.ω ι κ = basis_ring_hom_matrix h.ω ι κ' * (at_4 h.ω t).map (Int.castRingHom (algebraic_closure_zmod P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : algebraic_closure_zmod P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, basis_ring_hom_matrix, at_4, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem scalar_mul_map_identity (ι : 𝓞 L →+* algebraic_closure_zmod P) (a : 𝓞 L) :
    basis_ring_hom_matrix h.ω ι κ * (at_4 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (algebraic_closure_zmod P)) =
      ι a • basis_ring_hom_matrix h.ω ι κ := by
  rw [← matrix_map_ring_hom_commute]
  have : (a • (1 : Matrix κ κ (𝓞 L))).map ι = ι a • (1 : Matrix κ κ (algebraic_closure_zmod P)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [this, Matrix.smul_mul, Matrix.one_mul]

theorem reduction_map_le_self (S : h.W.M.Sub κ) (a : 𝓞 L) :
    (h.A.red P (h.e κ S)).map ((at_4 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (algebraic_closure_zmod P))) ≤
      h.A.red P (h.e κ S) := by
  refine le_trans (h.A.image_map_matrix_compatibility P (at_4 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S)).1 ((h.A.red P).mono ?_)
  have e0 : matrix_map_int_to_ring ℚ (at_4 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) = at_4 h.b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (field_matrix_toF_int_cast_map h.ω h.b h.b_eq _).symm
  rw [e0, ← h.e_map]
  refine OrderHomClass.mono (h.e κ) ?_
  have : toF (𝔽 := L) (a • (1 : Matrix κ κ (𝓞 L))) = (a : L) • (1 : Matrix κ κ L) := by
    ext i j
    by_cases hij : i = j <;> simp [toF, hij]
  rw [this]
  exact scalar_matrix_map_le_self_field_ext_galois_submodule _ _

theorem composed_map_le_self {X : (h.A.res P).M.Sub (κ × h.D)}
    (hX : ∀ a : 𝓞 L, X.map ((at_4 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (algebraic_closure_zmod P))) ≤ X)
    (t : Matrix κ' κ (𝓞 L)) (a : 𝓞 L) :
    (X.map ((at_4 h.ω t).map (Int.castRingHom (algebraic_closure_zmod P)))).map
        ((at_4 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (algebraic_closure_zmod P))) ≤
      X.map ((at_4 h.ω t).map (Int.castRingHom (algebraic_closure_zmod P))) := by
  have hc : (at_4 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (algebraic_closure_zmod P)) *
      (at_4 h.ω t).map (Int.castRingHom (algebraic_closure_zmod P)) =
      (at_4 h.ω t).map (Int.castRingHom (algebraic_closure_zmod P)) *
        (at_4 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (algebraic_closure_zmod P)) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← map_multiplicative_on_matrix_product, ← map_multiplicative_on_matrix_product, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, hc, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (hX a)

open Classical in
theorem exists_inverse_matrix (hP : good_function_structure_probabilistic_independence_bounds L P) (s : Finset (𝓞 L →+* algebraic_closure_zmod P)) (hs : ∀ ι, ι ∈ s) :
    ∃ W : Matrix h.D s (algebraic_closure_zmod P),
      (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) * W = 1 ∧ W * (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = 1 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hli : LinearIndependent (algebraic_closure_zmod P) (fun ι : s => fun j => ι.1 (h.ω j)) :=
    (linear_indep_reduction_mod_p (L := L) (P : ℕ) hP h.ω).comp (fun ι : s => ι.1) Subtype.val_injective
  have hcard : Fintype.card s = Fintype.card h.D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeUnivEquiv hs),
      card_all_embeddings_equals_degree (L := L) (P : ℕ) hP, Module.finrank_eq_card_basis h.b]
  let eqv : h.D ≃ s := Fintype.equivOfCardEq hcard.symm
  let define_val_composition : Matrix s s (algebraic_closure_zmod P) := (Matrix.of fun (ι : s) j => ι.1 (h.ω j)).submatrix id eqv.symm
  have hVs : IsUnit define_val_composition := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli.map' (LinearEquiv.funCongrLeft (algebraic_closure_zmod P) (algebraic_closure_zmod P) eqv.symm).toLinearMap (LinearEquiv.ker _)
  have differentiability_of_matrix_determinant : IsUnit define_val_composition.det := (Matrix.isUnit_iff_isUnit_det define_val_composition).mp hVs
  have hV : (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = define_val_composition.submatrix id eqv := by
    ext ι j
    simp [define_val_composition]
  refine ⟨define_val_composition⁻¹.submatrix eqv id, ?_, ?_⟩
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ eqv.bijective, Matrix.mul_nonsing_inv _ differentiability_of_matrix_determinant, Matrix.submatrix_id_id]
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.nonsing_inv_mul _ differentiability_of_matrix_determinant,
      Matrix.submatrix_one_equiv]

theorem sum_trace_eq_trace (hP : good_function_structure_probabilistic_independence_bounds L P) (s : Finset (𝓞 L →+* algebraic_closure_zmod P)) (hs : ∀ ι, ι ∈ s)
    (Y : (h.A.res P).M.Sub (κ' × h.D))
    (hY : ∀ a : 𝓞 L, Y.map ((at_4 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (algebraic_closure_zmod P))) ≤ Y) :
    ∑ ι ∈ s, finite_strict_complete_distance.theta_log_map (M := (h.A.res P).M) (Y.map (basis_ring_hom_matrix h.ω ι κ')) = finite_strict_complete_distance.theta_log_map (M := (h.A.res P).M) Y := by
  classical
  obtain ⟨W, hVW, hWV⟩ := h.exists_inverse_matrix hP s hs
  let h_bound_76 : Matrix (κ' × s) (κ' × h.D) (algebraic_closure_zmod P) :=
    (1 : Matrix κ' κ' (algebraic_closure_zmod P)) ⊗ₖ (Matrix.of fun (ι : s) j => ι.1 (h.ω j))
  let global_growth_estimate : Matrix (κ' × h.D) (κ' × s) (algebraic_closure_zmod P) := (1 : Matrix κ' κ' (algebraic_closure_zmod P)) ⊗ₖ W
  have h_growth_eq_one : global_growth_estimate * h_bound_76 = 1 := by
    simp only [global_growth_estimate, h_bound_76]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hWV, Matrix.one_kronecker_one]
  have height_bound_bilinear : ∀ (p : κ' × s) q, h_bound_76 p q = basis_ring_hom_matrix h.ω p.2.1 κ' p.1 q := by
    rintro ⟨k, ι⟩ ⟨k'', j⟩
    by_cases hk : k = k'' <;> simp [h_bound_76, basis_ring_hom_matrix, hk]
  have hlg : finite_strict_complete_distance.theta_log_map (M := (h.A.res P).M) (Y.map h_bound_76) = finite_strict_complete_distance.theta_log_map (M := (h.A.res P).M) Y := by
    refine le_antisymm (finite_strict_complete_distance.rank_map_leq _ _) ?_
    calc finite_strict_complete_distance.theta_log_map (M := (h.A.res P).M) Y = finite_strict_complete_distance.theta_log_map (M := (h.A.res P).M) ((Y.map h_bound_76).map global_growth_estimate) := by
          rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h_growth_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
      _ ≤ _ := finite_strict_complete_distance.rank_map_leq _ _
  have h_orthogonality_2 : ∀ ι' ι : s, ∑ j, W j ι * ι'.1 (h.ω j) = if ι' = ι then 1 else 0 := by
    intro ι' ι
    have := congrFun (congrFun hVW ι') ι
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
  have hpi : Y.map h_bound_76 = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun ι : s => Y.map (basis_ring_hom_matrix h.ω ι.1 κ') := by
    apply matroid_structure_entropy_decomposition_determinant_4.Sub.ext
    intro y
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]
    constructor
    · rintro ⟨x, hx, rfl⟩ ι
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
      refine ⟨x, hx, ?_⟩
      funext k
      simp only [mulVec_apply_x, height_bound_bilinear]
    · intro hy
      choose xs hxs hxy using fun ι : s => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mp (hy ι)
      let R : h.D → Matrix (κ' × h.D) (κ' × h.D) (algebraic_closure_zmod P) := fun j =>
        (at_4 h.ω (h.ω j • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (algebraic_closure_zmod P))
      refine ⟨∑ ι : s, ∑ j, W j ι • multiplicative_action_instance _ (R j) (xs ι), ?_, ?_⟩
      · refine Submodule.sum_mem _ fun ι _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp (hY (h.ω j)) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mpr ⟨xs ι, hxs ι, rfl⟩)
      · have h_b_le_c_n : ∀ j (p : κ' × s) q, (h_bound_76 * R j) p q = p.2.1 (h.ω j) * basis_ring_hom_matrix h.ω p.2.1 κ' p.1 q := by
          intro j p q
          have := congrFun (congrFun (h.scalar_mul_map_identity (κ := κ') p.2.1 (h.ω j)) p.1) q
          rw [Matrix.smul_apply, smul_eq_mul] at this
          rw [← this, Matrix.mul_apply, Matrix.mul_apply]
          simp only [height_bound_bilinear, R]
        funext ⟨k, ι'⟩
        have hA : ∀ (ι : s) j, multiplicative_action_instance _ h_bound_76 (multiplicative_action_instance _ (R j) (xs ι)) (k, ι') =
            ι'.1 (h.ω j) • multiplicative_action_instance _ (basis_ring_hom_matrix h.ω ι'.1 κ') (xs ι) k := by
          intro ι j
          rw [witt_matrix_action_mul, mulVec_apply_x, mulVec_apply_x, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [h_b_le_c_n, mul_smul]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hA, smul_smul]
        simp only [← Finset.sum_smul, h_orthogonality_2, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        exact congrFun (hxy ι') k
  rw [← hlg, hpi, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank]
  exact (Finset.sum_coe_sort s fun ι => finite_strict_complete_distance.theta_log_map (M := (h.A.res P).M) (Y.map (basis_ring_hom_matrix h.ω ι κ'))).symm

theorem sum_trace_reduction_identity (hP : good_function_structure_probabilistic_independence_bounds L P) (s : Finset (𝓞 L →+* algebraic_closure_zmod P)) (hs : ∀ ι, ι ∈ s)
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ ι ∈ s, finite_strict_complete_distance.theta_log_map (M := (h.A.res P).M) ((h.reduce_submodule_mod_p_field_valuation_galois ι S).map (t.map ι)) =
      finite_strict_complete_distance.theta_log_map (M := (h.A.res P).M) ((h.A.red P (h.e κ S)).map ((at_4 h.ω t).map (Int.castRingHom (algebraic_closure_zmod P)))) := by
  have hY := h.composed_map_le_self (P := P) (h.reduction_map_le_self (P := P) S) t
  rw [← h.sum_trace_eq_trace hP s hs _ hY]
  refine Finset.sum_congr rfl fun ι _ => ?_
  unfold reduce_submodule_mod_p_field_valuation_galois
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matrix_map_ring_hom_commute]

theorem frobenius_trace_invariance (ι ι' : 𝓞 L →+* algebraic_closure_zmod P) (hι : ∀ x, ι' x = ι x ^ (P : ℕ)) (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    finite_strict_complete_distance.theta_log_map (M := (h.A.res P).M) ((h.reduce_submodule_mod_p_field_valuation_galois ι' S).map (t.map ι')) =
      finite_strict_complete_distance.theta_log_map (M := (h.A.res P).M) ((h.reduce_submodule_mod_p_field_valuation_galois ι S).map (t.map ι)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : ExpChar (algebraic_closure_zmod P) (P : ℕ) := ExpChar.prime P.2
  have hfr : ∀ x : algebraic_closure_zmod P, x ^ (P : ℕ) = frobenius (algebraic_closure_zmod P) (P : ℕ) x := fun x => by rw [frobenius_def]
  have e1 : t.map ι' = (t.map ι).map (frobenius (algebraic_closure_zmod P) (P : ℕ)) := by
    ext i j
    simp [hι, hfr]
  have e2 : basis_ring_hom_matrix h.ω ι' κ = (basis_ring_hom_matrix h.ω ι κ).map (frobenius (algebraic_closure_zmod P) (P : ℕ)) := by
    ext k p
    simp only [basis_ring_hom_matrix, Matrix.map_apply]
    split_ifs <;> simp [hι, hfr]
  have key : t.map ι' * basis_ring_hom_matrix h.ω ι' κ = (t.map ι * basis_ring_hom_matrix h.ω ι κ).map fun x => x ^ (P : ℕ) := by
    rw [e1, e2, ← Matrix.map_mul]
    congr 1
  unfold reduce_submodule_mod_p_field_valuation_galois
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, key]
  exact h.frob P _ _

end Ext

end additive_combinatorics_sieve.Field
