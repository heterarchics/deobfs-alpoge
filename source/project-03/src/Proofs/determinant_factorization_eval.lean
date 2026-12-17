module
public import Proofs.cone_lift_height
public import Proofs.circuit_determinant_polynomial
public import Proofs.column_span_opaque_result
public import Proofs.cramer_det_span
public import Proofs.matrix_column_replacement
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data

open MvPolynomial Matrix bounded_height_framework.V.algebraic_independence_bounding

namespace determinant_span_membership

theorem matrix_determinant_identity_holds : span_decomposition_by_generators := by
  intro F V _ _ _ _ U m hm h0 aeval_scaling_homogeneous_norm_and_integral_dependence w hw
  classical
  obtain ⟨b, h_exists_4, h_deformation, hli⟩ := exists_linearIndependent F U
  have hfin : b.Finite := hli.setFinite
  letI := hfin.fintype
  have hcard : Fintype.card b ≤ m := hli.fintype_card_le_finrank.trans hm
  have hw' : w ∈ Submodule.span F (Set.range ((↑) : b → V)) := by rw [Subtype.range_coe, h_deformation]; exact hw
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R := F)).mp hw'
  obtain ⟨ι⟩ : Nonempty (b ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨Function.extend ι (fun x => f x • (x : V)) 0, fun j => ?_, ?_⟩
  · by_cases h : ∃ x, ι x = j
    · obtain ⟨x, rfl⟩ := h
      rw [ι.injective.extend_apply]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ (h_exists_4 x.2)
    · rw [Function.extend_apply' _ _ _ h]; exact h0
  · rw [← hf, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) fun j _ hj => ?_, Finset.sum_map]
    · exact Finset.sum_congr rfl fun x _ => ι.injective.extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hj (by simp [← hx])]; rfl

theorem determinant_factorization_determinant_span_membership {R E : Type} [CommRing R] {k : ℕ} (f : E → E → R) (I₀ : Fin k → E) (c : E → Fin k → R)
    (hl : ∀ e e', f e e' = ∑ i, c e i * f (I₀ i) e') (hr : ∀ e e', f e e' = ∑ i, c e' i * f e (I₀ i))
    (I I' : Fin k → E) :
    (Matrix.of fun a b => f (I a) (I' b)).det = (Matrix.of fun a i => c (I a) i).det *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')).det * (Matrix.of fun b i => c (I' b) i).det := by
  have hM : (Matrix.of fun a b => f (I a) (I' b)) = (Matrix.of fun a i => c (I a) i) *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')) * (Matrix.of fun b i => c (I' b) i)ᵀ := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
    calc f (I a) (I' b) = ∑ i, c (I a) i * f (I₀ i) (I' b) := hl _ _
      _ = ∑ i, c (I a) i * ∑ i', c (I' b) i' * f (I₀ i) (I₀ i') :=
          Finset.sum_congr rfl fun i _ => by rw [← hr]
      _ = ∑ i', ∑ i, c (I a) i * f (I₀ i) (I₀ i') * c (I' b) i' := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]

theorem bounded_degree_coefficient_polynomial {E τ κ : Type} [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
    (t₀ t₁ : τ) (ε : extended_index_type_height_bound_main_4 g τ → κ) (e e' : E) :
    main_estimates_and_descent (2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2)
      (indicator_map t₀ t₁ ε e e') := by
  classical
  set σ := (κ × E) ⊕ (τ → E × E)
  have hw : ∀ j b t p, main_estimates_and_descent 2 (action_2 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ))
      j b e e' t p) := by
    intro j b t p
    have h1 : main_estimates_and_descent 2 (1 : MvPolynomial σ ℤ) := by
      simpa using (bounded_poly_closure_properties_holds σ σ 2 0 0 0).2.2.2.1 (1 : ℤ) (by norm_num)
    have hX : ∀ v, main_estimates_and_descent 2 (X v : MvPolynomial σ ℤ) := fun v =>
      (bounded_poly_closure_properties_holds σ σ 1 2 (X v) 0).1 (by norm_num) ((bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 v)
    have h_idempotent_eq : ∀ v v', main_estimates_and_descent 2 (X v * X v' : MvPolynomial σ ℤ) := fun v v' =>
      (bounded_poly_closure_properties_holds σ σ 1 1 (X v) (X v')).2.2.2.2.2.2.1 ((bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 v)
        ((bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 v')
    unfold action_2
    split_ifs
    all_goals first | exact h1 | exact (bounded_poly_closure_properties_holds σ σ 2 0 0 0).2.1 | exact hX _ | exact h_idempotent_eq _ _
  unfold indicator_map
  have hq : ∀ j b q, main_estimates_and_descent (Fintype.card τ * 2 + 1)
      ((∏ t, action_2 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) *
        X (Sum.inr q)) := by
    intro j b q
    have hp := ((bounded_poly_closure_properties_holds σ τ 2 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun t => action_2 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t))
      fun t _ => hw j b t (q t)).2
    rw [Finset.card_univ] at hp
    exact (bounded_poly_closure_properties_holds σ σ _ 1 _ _).2.2.2.2.2.2.1 hp ((bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 _)
  have hsq : ∀ j b, main_estimates_and_descent (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ)
      (∑ q : τ → E × E, (∏ t, action_2 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t
        (q t)) * X (Sum.inr q)) := by
    intro j b
    have := ((bounded_poly_closure_properties_holds σ (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
      fun q _ => hq j b q).1
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod] at this; exact this
  have h_remaining_14 : (bool_filter_set t₀ t₁).card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have quadratic_form_bound_by_rank : ∀ j, main_estimates_and_descent (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2)
      (∑ b ∈ bool_filter_set t₀ t₁, ∑ q : τ → E × E, (∏ t, action_2 t₀ t₁
        (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) * X (Sum.inr q)) := by
    intro j
    have := ((bounded_poly_closure_properties_holds σ Bool _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (bool_filter_set t₀ t₁) _ fun b _ => hsq j b).1
    exact (bounded_poly_closure_properties_holds σ σ _ _ _ 0).1 (by omega) this
  have := ((bounded_poly_closure_properties_holds σ (Fin (g ^ 2)) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun j _ => quadratic_form_bound_by_rank j).1
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact (bounded_poly_closure_properties_holds σ σ _ _ _ 0).1 (by omega) this

theorem exists_eval_ne_zero_charZero {F E τ : Type} [Field F] [CharZero F] [Fintype E] [DecidableEq E] [Fintype τ]
    [DecidableEq τ] {g k : ℕ} (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)
    (ht₁ : (∃ t, t ≠ t₀) → t₁ ≠ t₀) (hInv : symmetric_matrix_nonsingular_combination) (hsym : ∀ t, (B t).IsSymm)
    (h_bilinear_symm : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u) (hli : LinearIndependent F B)
    (hH : Submodule.span F (Set.range H) = ⊤) (col : Fin k → τ × E) (I₀ : Fin k → E) (c : E → Fin k → F)
    (discrete_gaussian_lattice : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t)) (A₀ : Matrix (Fin k) (Fin k) F)
    (hA : ∀ i j, A₀ i j = H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2) (h_det_ne_zero_6 : A₀.det ≠ 0) (h_k_le_g : k ≤ g)
    (hk : 0 < k) :
    ∃ p : extended_index_type_height_bound_main_4 g τ × Fin g → F, eval p (Matrix.of fun i i' => eval_2 H B t₀ t₁ (I₀ i) (I₀ i')).det ≠ 0 := by
  classical
  set q_expansion_image_ball : τ → Matrix (Fin k) (Fin k) F := fun t => Matrix.of fun i i' => H (I₀ i) ⬝ᵥ B t *ᵥ H (I₀ i') with h_extra_bound_3
  have h_is_symm : ∀ t, (q_expansion_image_ball t).IsSymm := fun t => by
    show (q_expansion_image_ball t)ᵀ = q_expansion_image_ball t
    exact Matrix.ext fun i i' => by simp [h_extra_bound_3, h_bilinear_symm t (H (I₀ i'))]
  have existence_of_differentiable_determinant_function : ∀ x : Fin k → F, (∀ t, q_expansion_image_ball t *ᵥ x = 0) → x = 0 := by
    intro x hx
    set y : Fin g → F := ∑ i', x i' • H (I₀ i') with hy
    have hy1 : ∀ t i, H (I₀ i) ⬝ᵥ B t *ᵥ y = 0 := by
      intro t i
      have := congrFun (hx t) i
      simp only [h_extra_bound_3, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      simp only [hy, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [← this]; exact Finset.sum_congr rfl fun i' _ => by simp only [dotProduct, mulVec]; ring
    have hy2 : ∀ t, B t *ᵥ y = 0 := fun t => dot_product_zero_implies_zero H hH _ fun e => by
      rw [dotProduct_comm, dotProduct_mulVec, discrete_gaussian_lattice, sum_dotProduct]
      simp only [smul_dotProduct, ← dotProduct_mulVec, hy1, smul_eq_mul, mul_zero, Finset.sum_const_zero]
    apply Matrix.eq_zero_of_vecMul_eq_zero h_det_ne_zero_6
    funext j
    have h0 : y ⬝ᵥ B (col j).1 *ᵥ H (col j).2 = 0 := by rw [h_bilinear_symm, hy2, dotProduct_zero]
    rw [Pi.zero_apply, ← h0, hy, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    show ∑ i, x i * A₀ i j = ∑ i, x i * (H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2)
    simp only [hA]
  have h_span_eq_2 : Submodule.span F (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) =
      ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr kernel_nonzero)
    apply hφ
    have hδ : ∀ t, φ (fun j => if t = j then 1 else 0) = 0 := by
      have derivation_comb_zero : ∑ t, φ (fun j => if t = j then 1 else 0) • B t = 0 := by
        refine Matrix.ext fun a b => ?_
        have hm := hle (Submodule.subset_span ⟨(Pi.single a 1, Pi.single b 1), rfl⟩)
        rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hm
        simpa [Matrix.sum_apply, mul_comm] using hm
      intro t
      exact linearIndependent_iff'.mp hli Finset.univ _ derivation_comb_zero t (Finset.mem_univ t)
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]; simp [hδ]
  set matrix_def_2 : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det
    with h_weight_drop
  set h_poly_split_bound : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (X t).2 else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (X t).2
      else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det with height_bound_witness_2
  let pt : (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) → (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) →
      extended_index_type_height_bound_main_4 g τ × Fin g → F := fun valuation_embedding_lifting full_theorem_hypotheses_bundle v =>
    (if v.1.2.2.2 then (if v.1.2.1 then full_theorem_hypotheses_bundle v.1.1 v.1.2.2.1 else valuation_embedding_lifting v.1.1 v.1.2.2.1).2
      else (if v.1.2.1 then full_theorem_hypotheses_bundle v.1.1 v.1.2.2.1 else valuation_embedding_lifting v.1.1 v.1.2.2.1).1) v.2
  have hα : ∀ valuation_embedding_lifting full_theorem_hypotheses_bundle j i i', eval (pt valuation_embedding_lifting full_theorem_hypotheses_bundle) (Matrix.of fun s t => gate_polynomial H B t₀ t₁ j false (I₀ i) (I₀ i') t s).det =
      matrix_def_2 (valuation_embedding_lifting j) i i' := by
    intro valuation_embedding_lifting full_theorem_hypotheses_bundle j i i'
    rw [RingHom.map_det]; simp only [h_weight_drop, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [gate_polynomial_eval_expansion, pt]
  have hβ : ∀ valuation_embedding_lifting full_theorem_hypotheses_bundle j i i', eval (pt valuation_embedding_lifting full_theorem_hypotheses_bundle) (Matrix.of fun s t => gate_polynomial H B t₀ t₁ j true (I₀ i) (I₀ i') t s).det =
      h_poly_split_bound (full_theorem_hypotheses_bundle j) i i' := by
    intro valuation_embedding_lifting full_theorem_hypotheses_bundle j i i'
    rw [RingHom.map_det]; simp only [height_bound_witness_2, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [gate_polynomial_eval_expansion, pt]
  have is_unit_preserved_under_ring_map : ∀ valuation_embedding_lifting full_theorem_hypotheses_bundle, (eval (pt valuation_embedding_lifting full_theorem_hypotheses_bundle)).mapMatrix (Matrix.of fun i i' => eval_2 H B t₀ t₁ (I₀ i) (I₀ i')) =
      ∑ j, (matrix_def_2 (valuation_embedding_lifting j) + if t₁ = t₀ then 0 else h_poly_split_bound (full_theorem_hypotheses_bundle j)) := fun valuation_embedding_lifting full_theorem_hypotheses_bundle => Matrix.ext fun i i' => by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply]
    unfold eval_2; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    by_cases h : t₁ = t₀
    · rw [show bool_filter_set t₀ t₁ = {false} from if_pos h, Finset.sum_singleton, hα]
      simp [h]
    · rw [show bool_filter_set t₀ t₁ = Finset.univ from if_neg h, Fintype.sum_bool, hα, hβ]
      rw [if_neg h, Matrix.add_apply, add_comm]
  obtain ⟨left_inv_2, hmem, det_bound_divisibility⟩ := hInv F τ k q_expansion_image_ball h_is_symm existence_of_differentiable_determinant_function
  by_cases kernel_nonzero : t₁ = t₀
  · have cubic_diophantine_bound_for_helper_fn : ∀ t, t = t₀ := fun t => by_contra fun h => (ht₁ ⟨t, h⟩) kernel_nonzero
    letI : Unique τ := ⟨⟨t₀⟩, cubic_diophantine_bound_for_helper_fn⟩
    have expansion_image_ball : ∀ X, matrix_def_2 X = q_expansion_image_ball t₀ := fun X => Matrix.ext fun i i' => by
      simp [h_weight_drop, h_extra_bound_3, Matrix.det_unique, cubic_diophantine_bound_for_helper_fn default]
    have in_span_ball : left_inv_2 ∈ Submodule.span F {q_expansion_image_ball t₀} := by
      refine (Submodule.span_le.mpr ?_) hmem
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · rw [cubic_diophantine_bound_for_helper_fn t]; exact Submodule.subset_span rfl
      · rw [cubic_diophantine_bound_for_helper_fn t, cubic_diophantine_bound_for_helper_fn t', sub_self]; exact Submodule.zero_mem _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp in_span_ball
    have hb : (q_expansion_image_ball t₀).det ≠ 0 := by intro h0; apply det_bound_divisibility; rw [← ha, Matrix.det_smul, h0, mul_zero]
    refine ⟨pt (fun _ _ => 0) (fun _ _ => 0), ?_⟩
    have hm := is_unit_preserved_under_ring_map (fun _ _ => 0) (fun _ _ => 0)
    rw [RingHom.map_det]
    erw [hm]
    simp only [kernel_nonzero, if_true, add_zero, expansion_image_ball, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul F, Matrix.det_smul]
    have hg : (g : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero _ (by simpa using pow_ne_zero 2 hg)) hb
  · have alpha_vanishes : matrix_def_2 (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [h_weight_drop, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₁ fun s => by simp [kernel_nonzero]
    have h_witness_40 : h_poly_split_bound (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [height_bound_witness_2, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₀ fun s => by simp
    set U : Set (Matrix (Fin k) (Fin k) F) := {M | ∃ X Y, M = matrix_def_2 X + h_poly_split_bound Y} with hU
    have hle : Submodule.span F (Set.range q_expansion_image_ball ∪ {N | ∃ t t' C, N = q_expansion_image_ball t * C * q_expansion_image_ball t' - q_expansion_image_ball t' * C * q_expansion_image_ball t}) ≤
        Submodule.span F U := by
      rw [Submodule.span_le]
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · refine Submodule.span_mono ?_ (main_result_public_determinant_span_membership F τ g k B (fun i => H (I₀ i)) t₀ h_span_eq_2 t)
        rintro _ ⟨X, rfl⟩; exact ⟨X, fun _ => 0, by rw [h_witness_40, add_zero]⟩
      · refine Submodule.span_mono ?_
          (commutator_determinant_span_result F τ g k B (fun i => H (I₀ i)) t₀ t₁ (Ne.symm kernel_nonzero) hsym h_span_eq_2 t t' C)
        rintro _ ⟨Y, rfl⟩; exact ⟨fun _ => 0, Y, by rw [alpha_vanishes, zero_add]⟩
    have hdim : Module.finrank F (Matrix (Fin k) (Fin k) F) ≤ g ^ 2 := by
      have := Nat.mul_le_mul h_k_le_g h_k_le_g
      simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]; nlinarith [this]
    have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (a : F) M, M ∈ U → a • M ∈ U := by
      rintro a _ ⟨X, Y, rfl⟩
      refine ⟨Function.update X t₁ (a • (X t₁).1, (X t₁).2), Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2), ?_⟩
      rw [smul_add]
      congr 1
      · refine Matrix.ext fun i i' => ?_
        simp only [h_weight_drop, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := det_column_expansion t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else
            (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht]) (fun s => by simp [kernel_nonzero, smul_dotProduct])
        simpa using this.symm
      · refine Matrix.ext fun i i' => ?_
        simp only [height_bound_witness_2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := det_column_expansion t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Y t).2 else if t = t₁ then
            H (I₀ i') ⬝ᵥ B s *ᵥ (Y t).2 else (Y t).1 ⬝ᵥ B s *ᵥ (Y t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht, ht])
          (fun s => by simp [kernel_nonzero, mulVec_smul, dotProduct_smul])
        simpa using this.symm
    have h_zero_in_u : (0 : Matrix (Fin k) (Fin k) F) ∈ U := ⟨fun _ => 0, fun _ => 0, by rw [alpha_vanishes, h_witness_40, add_zero]⟩
    obtain ⟨u, hu, hsum⟩ := matrix_determinant_identity_holds F _ U (g ^ 2) hdim h_zero_in_u aeval_homogeneous_scaling_span_integrality_transcendence left_inv_2 (hle hmem)
    have hu' : ∀ j, ∃ X Y, u j = matrix_def_2 X + h_poly_split_bound Y := fun j => hu j
    choose valuation_embedding_lifting full_theorem_hypotheses_bundle val_prop_x using hu'
    refine ⟨pt valuation_embedding_lifting full_theorem_hypotheses_bundle, ?_⟩
    have hm := is_unit_preserved_under_ring_map valuation_embedding_lifting full_theorem_hypotheses_bundle
    rw [RingHom.map_det]
    erw [hm]
    simp only [kernel_nonzero, if_false]
    have hs : ∑ j, (matrix_def_2 (valuation_embedding_lifting j) + h_poly_split_bound (full_theorem_hypotheses_bundle j)) = left_inv_2 := by
      rw [← hsum]; exact Finset.sum_congr rfl fun j _ => (val_prop_x j).symm
    rw [hs]; exact det_bound_divisibility

end determinant_span_membership

open determinant_span_membership in
public theorem main_theorem_export_reexport : determinant_span_membership := by
  intro hInv G G' hG s g k E τ F _ _ _ _ _ _ H B col hs hsym hli hH N hrank
  classical
  obtain ⟨t₀⟩ := ‹Nonempty τ›
  have hN : ∀ e q, N e q = H e ⬝ᵥ B q.1 *ᵥ H q.2 := fun _ _ => rfl
  have h_bilinear_symm : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u := fun t u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hsym t).eq, dotProduct_comm]
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; subst h0
      have hz : ∀ e q, N e q = 0 := fun e q => by
        have := congrFun (hrank.2 ![q]) ![e]
        simpa [submatrix_det, Matrix.det_fin_one] using this
      apply hli.ne_zero t₀
      have boolean_component_weight : ∀ e', B t₀ *ᵥ H e' = 0 := fun e' => dot_product_zero_implies_zero H hH _ fun e => by
        rw [dotProduct_comm]; exact hz e (t₀, e')
      have height_bound_bilinear : ∀ a, B t₀ a = 0 := fun a => dot_product_zero_implies_zero H hH _ fun e' => by
        have := congrFun (boolean_component_weight e') a; simpa [mulVec] using this
      exact Matrix.ext fun a b => by simpa using congrFun (height_bound_bilinear a) b
    · exact h0
  have hng : Fintype.card τ ≤ g ^ 2 := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix, Module.finrank_self, sq] using this
  obtain ⟨I₀, hA, c, hc⟩ := column_span_implies_opaque_result E (τ × E) F k N col hrank
  set A₀ : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => N (I₀ i) (col j) with hA₀
  have h_det_ne_zero_6 : A₀.det ≠ 0 := hA
  have h_k_le_g : k ≤ g := by
    have hmul : A₀ = (Matrix.of fun i a => H (I₀ i) a) *
        (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F) := by
      refine Matrix.ext fun i j => ?_; simp [hA₀, hN, Matrix.mul_apply, dotProduct]
    have h1 := Matrix.rank_of_isUnit A₀ ((Matrix.isUnit_iff_isUnit_det A₀).mpr (isUnit_iff_ne_zero.mpr h_det_ne_zero_6))
    have h2 := Matrix.rank_mul_le_right (Matrix.of fun i a => H (I₀ i) a)
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    have h3 := Matrix.rank_le_card_height
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    rw [← hmul, h1] at h2; simp at h2 h3; omega
  have discrete_gaussian_lattice : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t) := fun e t => by
    have := dot_product_zero_implies_zero H hH (H e ᵥ* B t - ∑ i, c e i • (H (I₀ i) ᵥ* B t)) fun a => by
      rw [sub_dotProduct, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec]
      rw [sub_eq_zero]; exact hc e (t, a)
    exact sub_eq_zero.mp this
  have hleft : ∀ e t a, H e ⬝ᵥ B t *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B t *ᵥ H a) := fun e t a => hc e (t, a)
  have hright : ∀ e t a, H a ⬝ᵥ B t *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B t *ᵥ H (I₀ i)) := fun e t a => by
    rw [h_bilinear_symm t (H a), hleft]; exact Finset.sum_congr rfl fun i _ => by rw [h_bilinear_symm t (H (I₀ i))]
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : τ, (∃ t, t ≠ t₀) → t₁ ≠ t₀ := by
    by_cases h : ∃ t, t ≠ t₀
    · obtain ⟨t, ht⟩ := h; exact ⟨t, fun _ => ht⟩
    · exact ⟨t₀, fun h' => absurd h' h⟩
  have fiber_sign_card_bound : Fintype.card (extended_index_type_height_bound_main_4 g τ) ≤ Fintype.card (Fin (4 * g ^ 4)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := Nat.mul_le_mul_left (g ^ 2) hng
    nlinarith [this]
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le fiber_sign_card_bound
  set M₀ : Matrix (Fin k) (Fin k) (MvPolynomial (extended_index_type_height_bound_main_4 g τ × Fin g) F) :=
    Matrix.of fun i i' => eval_2 H B t₀ t₁ (I₀ i) (I₀ i') with h_continuous_bound
  set h_val_order := C ((A₀.det)⁻¹ ^ 2) * M₀.det with h_decomp_4
  have exists_orthogonal_nilpotent_element : ∀ I, submatrix_det N col I = (Matrix.of fun a i => c (I a) i).det * A₀.det := fun I => by
    rw [← Matrix.det_mul]; unfold submatrix_det; congr 1
    refine Matrix.ext fun a j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, hA₀]; rw [hc]
  have h_criterion : ∀ I : Fin k → E, (Matrix.of fun a i => (C (c (I a) i) : MvPolynomial (extended_index_type_height_bound_main_4 g τ × Fin g) F)).det =
      C (Matrix.of fun a i => c (I a) i).det := fun I => by rw [RingHom.map_det]; rfl
  have key : ∀ I I', C (submatrix_det N col I * submatrix_det N col I') * h_val_order =
      (Matrix.of fun a b => eval_2 H B t₀ t₁ (I a) (I' b)).det := fun I I' => by
    rw [determinant_factorization_determinant_span_membership (eval_2 H B t₀ t₁) I₀ (fun e i => C (c e i))
      (fun e e' => pairing_expand_right H B t₀ t₁ I₀ c hleft discrete_gaussian_lattice e e')
      (fun e e' => pairing_expand_left H B t₀ t₁ I₀ c hright discrete_gaussian_lattice e e') I I']
    beta_reduce
    rw [h_criterion, h_criterion, h_decomp_4, exists_orthogonal_nilpotent_element, exists_orthogonal_nilpotent_element]
    have hs : (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
        (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det := by
      rw [show (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
          (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det *
            (A₀.det * (A₀.det)⁻¹) ^ 2 by ring, mul_inv_cancel₀ h_det_ne_zero_6, one_pow, mul_one]
    rw [← mul_assoc, ← map_mul, hs, map_mul, h_continuous_bound]; ring
  refine ⟨hk, rename (Prod.map ε id) h_val_order, ?_, ?_, fun I I' m => ?_⟩
  · intro h0
    have hinj : Function.Injective (Prod.map ε (id : Fin g → Fin g)) := ε.injective.prodMap Function.injective_id
    have relation_val_eq : h_val_order = 0 := rename_injective _ hinj (h0.trans (map_zero _).symm)
    obtain ⟨p, hp⟩ : ∃ p, eval p M₀.det ≠ 0 :=
      exists_eval_ne_zero_charZero H B t₀ t₁ ht₁ hInv hsym h_bilinear_symm hli hH col I₀ c discrete_gaussian_lattice A₀ (fun i j => rfl) h_det_ne_zero_6 h_k_le_g hk
    apply hp
    have := congrArg (eval p) relation_val_eq
    rw [h_decomp_4, map_mul, eval_C, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (inv_ne_zero h_det_ne_zero_6))
  · have h1 : M₀.det.IsHomogeneous (∑ _i : Fin k, (2 * Fintype.card τ - 2)) :=
      det_of_homogeneous_matrix_is_homogeneous_determinant_span_membership _ _ fun i i' => pairing_is_homogeneous H B t₀ t₁ _ _
    have h2 := (isHomogeneous_C (extended_index_type_height_bound_main_4 g τ × Fin g) ((A₀.det)⁻¹ ^ 2)).mul h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add] at h2
    convert h2.rename_isHomogeneous (f := Prod.map ε id) using 1
    exact Nat.mul_comm _ _
  · refine ⟨(sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)
      (Matrix.of fun a b => indicator_map t₀ t₁ ε (I a) (I' b)).det).coeff m, ?_, ?_, ?_⟩
    · have := homogeneous_coefficients_lemmas.det ((sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)).toRingHom.mapMatrix
        (Matrix.of fun a b => indicator_map t₀ t₁ ε (I a) (I' b))) fun a b => pairing_sum_alg_equiv_degree_one t₀ t₁ ε _ _
      rw [← RingHom.map_det] at this
      simpa using this m
    · have det_bound_divisibility := (bounded_poly_closure_properties_holds ((Fin (4 * g ^ 4) × E) ⊕ (τ → E × E)) (Fin k) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun a b => indicator_map t₀ t₁ ε (I a) (I' b)) fun a b => bounded_degree_coefficient_polynomial t₀ t₁ ε (I a) (I' b)
      have co_intertwining := (bounded_poly_closure_properties_holds (Fin (4 * g ^ 4) × E) (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ det_bound_divisibility m
      refine (bounded_poly_closure_properties_holds (τ → E × E) (τ → E × E) _ _ _ 0).1 ?_ co_intertwining
      rw [Fintype.card_fin]
      have h_log_height_bound_17 := hG.1
      have hE : Fintype.card E ≤ G^[0] s := by simp; omega
      have hg0 : g ≤ G^[0] s := by simp; omega
      have h_idempotent := h_log_height_bound_17.dual_scalar_mul_le hE hE
      have hgg := h_log_height_bound_17.dual_scalar_mul_le hg0 hg0
      have hn1 : Fintype.card τ ≤ G^[0 + 1] s := hng.trans (by rw [sq]; exact hgg)
      have house_pow_le_pow_house := h_log_height_bound_17.two_pow_q_le_C h_idempotent hn1
      have h3 : ∀ x, x ≤ G^[2] s → x ≤ G^[3] s := fun x hx => h_log_height_bound_17.up hx (by norm_num)
      have hX1 := h_log_height_bound_17.billion_le_triple_iterate s
      have house_pow_le_pow_instance := h3 _ house_pow_le_pow_house
      have hn3 := h3 _ (h_log_height_bound_17.up hn1 (by norm_num))
      have hg3 := h3 _ (h_log_height_bound_17.up (show g ^ 2 ≤ G^[0 + 1] s by rw [sq]; exact hgg) (by norm_num))
      have k_at_least_three : k ≤ G^[3] s := h_k_le_g.trans ((show g ≤ s by omega).trans (h_log_height_bound_17.le_iterate_self 3 s))
      have reduction_coordinate_height_dichotomy : 6 * G^[3] s ≤ G^[3] s * G^[3] s := Nat.mul_le_mul_right _ (by omega)
      have hsum : 2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2 + k ≤
          G^[3] s * G^[3] s := by omega
      have h_idempotent_eq := h_log_height_bound_17.dual_scalar_mul_le (le_refl (G^[3] s)) (le_refl (G^[3] s))
      have h_entropy_subadditive := h_log_height_bound_17.dual_scalar_mul_le (h_log_height_bound_17.up (le_refl (G^[3] s)) (by norm_num : 3 ≤ 3 + 1)) h_idempotent_eq
      exact hG.le ((Nat.mul_le_mul k_at_least_three hsum).trans h_entropy_subadditive) (by norm_num)
    · have hsub : (fun q : Fin (4 * g ^ 4) × Fin g => ∑ e, C (H e q.2) * X (q.1, e)) ∘ Prod.map ε id =
          coeff_eval_linear_map (κ := Fin (4 * g ^ 4)) H ε := rfl
      rw [← coeff_C_mul, aeval_rename, hsub]
      have h2 : C (submatrix_det N col I * submatrix_det N col I') * aeval (coeff_eval_linear_map H ε) h_val_order =
          aeval (coeff_eval_linear_map H ε) (C (submatrix_det N col I * submatrix_det N col I') * h_val_order) := by
        simp only [map_mul, aeval_C, algebraMap_eq]
      rw [h2, key, AlgHom.map_det]
      have h3 : (aeval (coeff_eval_linear_map H ε)).mapMatrix (Matrix.of fun a b => eval_2 H B t₀ t₁ (I a) (I' b)) =
          (kaehler_lift_from_P H B).mapMatrix (Matrix.of fun a b => indicator_map t₀ t₁ ε (I a) (I' b)) :=
        Matrix.ext fun a b => by
          rw [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Matrix.of_apply,
            Matrix.of_apply, circuit_det_aeval_identity]
      rw [h3, ← RingHom.map_det]
      simp only [kaehler_lift_from_P, RingHom.comp_apply, coeff_map]
      rfl

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
