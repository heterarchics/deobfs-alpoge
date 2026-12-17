import Proofs.hypothesis_chain_props

noncomputable section

open Finset

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

private lemma derivation_kahler_differential_linearity (E : Derivation k K K) {w : K} {c z : Fin n → K}
    (h : KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) :
    E w = ∑ i, c i * E (z i) := by
  have := congrArg E.liftKaehlerDifferential h
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D] using this

private lemma derivation_vanishing_on_basis_implies_zero {y : Fin d → K} {A : Subalgebra k K} [IsFractionRing A K]
    {z : Fin n → K} {a : Fin n → ℕ} (hc : formally_smooth_data_structure k y A z a) (E : Derivation k K K)
    (hE : ∀ i, E (z i) = 0) : E = 0 := by
  have hA : ∀ w ∈ A, E w = 0 := by
    intro w hw
    obtain ⟨c, -, h_aeval_eq_submodule⟩ := hc.span w hw
    simp [derivation_kahler_differential_linearity E h_aeval_eq_submodule, hE]
  ext x
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective A x
  simp [Derivation.leibniz_div, hA _ u.2, hA _ v.2]

private lemma basis_determinant_nonzero_discriminant_height_main {y : Fin d → K} {A : Subalgebra k K} [IsFractionRing A K]
    (D : Module.Basis (Fin n) K (Derivation k K K)) {z : Fin n → K} {a : Fin n → ℕ}
    (hc : formally_smooth_data_structure k y A z a) : derivative_product D z ≠ 0 := by
  intro h0
  obtain ⟨v, frame_derivative_formula, h_eval_property⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr (show (Matrix.of fun i j => D j (z i)).det = 0 from h0)
  apply frame_derivative_formula
  have hE : (∑ j, v j • D j) = 0 := by
    apply derivation_vanishing_on_basis_implies_zero hc
    intro i
    have := congrFun h_eval_property i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  funext j
  exact Fintype.linearIndependent_iff.mp D.linearIndependent v hE j

private lemma exists_dual_derivations_for_independent_elements {z : Fin n → K} (D : Fin n → Derivation k K K)
    (h : derivative_product D z ≠ 0) : ∃ δ : Fin n → Derivation k K K, ∀ i m, δ i (z m) = if m = i then 1 else 0 := by
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D j (z i) with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  refine ⟨fun i => ∑ j, M⁻¹ j i • D j, fun i m => ?_⟩
  have := congrFun (congrFun (Matrix.mul_nonsing_inv M hu) m) i
  simpa [Matrix.mul_apply, Matrix.one_apply, hM, mul_comm] using this

private lemma derivation_decomposition_via_dual_derivations {y : Fin d → K} {A : Subalgebra k K} {z : Fin n → K} {a : Fin n → ℕ}
    (hc : formally_smooth_data_structure k y A z a) {δ : Fin n → Derivation k K K}
    (hδ : ∀ i m, δ i (z m) = if m = i then 1 else 0) {w : K} (hw : w ∈ A) :
    (∀ i, δ i w ∈ A) ∧ ∀ E : Derivation k K K, E w = ∑ i, δ i w * E (z i) := by
  obtain ⟨c, hermitian_matrix_eq, h_aeval_eq_submodule⟩ := hc.span w hw
  have key : ∀ i, δ i w = c i := fun i => by
    rw [derivation_kahler_differential_linearity (δ i) h_aeval_eq_submodule]
    simp [hδ]
  exact ⟨fun i => key i ▸ hermitian_matrix_eq i, fun E => by simp_rw [key]; exact derivation_kahler_differential_linearity E h_aeval_eq_submodule⟩

private lemma determinant_in_subalgebra {A : Subalgebra k K} (C : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, C i j ∈ A) : C.det ∈ A := by
  have := RingHom.map_det (algebraMap A K) (Matrix.of fun i j => (⟨C i j, h i j⟩ : A))
  have e : (algebraMap A K).mapMatrix (Matrix.of fun i j => (⟨C i j, h i j⟩ : A)) = C := by
    ext; rfl
  rw [e] at this
  rw [← this]
  exact SetLike.coe_mem _

private lemma vandermonde_scaling_by_scalar (r : K) (x : Fin d → K) :
    distance_p1X_2L (fun j => r * x j) = r ^ (∑ i : Fin d, (univ.erase i).card) * distance_p1X_2L x := by
  simp only [distance_p1X_2L, ← mul_sub, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]

private lemma vandermonde_nonzero_for_injective {x : Fin d → K} (hx : Function.Injective x) : distance_p1X_2L x ≠ 0 := by
  simp only [distance_p1X_2L, prod_ne_zero_iff, mem_univ, mem_erase, ne_eq, sub_eq_zero]
  intro i _ j hji h
  exact hji.1 (hx h).symm

private lemma derivation_of_product_formula_discriminant_height_main (E : Derivation k K K) (x : Fin n → K) (b : Fin n → ℕ)
    (hx : ∀ i, x i ≠ 0) : E (∏ i, x i ^ b i) = (∏ i, x i ^ b i) * ∑ i, b i * E (x i) / x i := by
  suffices ∀ s : Finset (Fin n),
      E (∏ i ∈ s, x i ^ b i) = (∏ i ∈ s, x i ^ b i) * ∑ i ∈ s, b i * E (x i) / x i from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, Derivation.leibniz, ih, Derivation.leibniz_pow]
    have hxj := hx j
    rcases hb : b j with _ | m
    · simp
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

private lemma ratio_of_products_in_subalgebra {y : Fin d → K} (hy : Function.Injective y) {A : Subalgebra k K}
    {z z' : Fin n → K} {a a' : Fin n → ℕ} (hc : formally_smooth_data_structure k y A z a) (hc' : formally_smooth_data_structure k y A z' a') :
    (∏ i, z' i ^ a' i) / ∏ i, z i ^ a i ∈ A := by
  obtain ⟨l, hl, -, h1, -⟩ := hc.monomial
  obtain ⟨l', hl', h_mem_23, -, h2'⟩ := hc'.monomial
  have hinj : Function.Injective fun j => y j / y l := fun i j h => hy ((div_left_inj' hl).mp h)
  have hg0 := vandermonde_nonzero_for_injective hinj
  have hP : ∏ i, z i ^ a i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc.mem i).2
  have hr0 : y l / y l' ≠ 0 := div_ne_zero hl hl'
  have hg : distance_p1X_2L (fun j => y j / y l') =
      (y l / y l') ^ (∑ i : Fin d, (univ.erase i).card) * distance_p1X_2L (fun j => y j / y l) := by
    rw [← vandermonde_scaling_by_scalar]
    congr 1
    funext j
    field_simp
  have e : (∏ i, z' i ^ a' i) / ∏ i, z i ^ a i = (∏ i, z' i ^ a' i) / distance_p1X_2L (fun j => y j / y l') *
      (y l / y l') ^ (∑ i : Fin d, (univ.erase i).card) * (distance_p1X_2L (fun j => y j / y l) / ∏ i, z i ^ a i) := by
    rw [hg]
    field_simp
  rw [e]
  exact mul_mem (mul_mem h2' (pow_mem (h_mem_23 l) _)) h1

private lemma individual_quotient_in_subalgebra {y : Fin d → K} {A : Subalgebra k K} {z : Fin n → K}
    {a : Fin n → ℕ} (hc : formally_smooth_data_structure k y A z a) {t : Fin n → K} (ht : ∀ m, t m ∈ A)
    (hS : ∑ m, t m / z m ∈ A) (j : Fin n) : t j / z j ∈ A := by
  apply hc.coprime j (t j) (ht j)
  have e2 : ∑ m ∈ univ.erase j, t m / z m * ∏ p ∈ univ.erase j, z p =
      ∑ m ∈ univ.erase j, t m * ∏ p ∈ (univ.erase j).erase m, z p := by
    refine sum_congr rfl fun m hm => ?_
    rw [← mul_prod_erase _ _ hm]
    field_simp [(hc.mem m).2]
  have e : t j * (∏ m ∈ univ.erase j, z m) / z j = (∑ m, t m / z m) * (∏ m ∈ univ.erase j, z m) -
      ∑ m ∈ univ.erase j, t m * ∏ p ∈ (univ.erase j).erase m, z p := by
    rw [← e2, ← add_sum_erase (s := univ) (f := fun m => t m / z m) (mem_univ j), add_mul, sum_mul]
    ring
  rw [e]
  exact sub_mem (mul_mem hS (prod_mem fun m _ => (hc.mem m).1))
    (sum_mem fun m _ => mul_mem (ht m) (prod_mem fun p _ => (hc.mem p).1))

theorem main_theorem_jacobian_nonvanishing : property_discriminant_height_main_3 := by
  intro k K _ _ _ _ n d y A _ D z z' a a' hy hc hc'
  have left_kernel_of_one_minus_eps := basis_determinant_nonzero_discriminant_height_main D hc
  obtain ⟨δ, hδ⟩ := exists_dual_derivations_for_independent_elements (⇑D) left_kernel_of_one_minus_eps
  have exp_nilpotent_intertiner := fun w (hw : w ∈ A) => derivation_decomposition_via_dual_derivations hc hδ hw
  set C : Matrix (Fin n) (Fin n) K := Matrix.of fun m i => δ i (z' m) with hC
  have hCA : ∀ m i, C m i ∈ A := fun m i => (exp_nilpotent_intertiner _ (hc'.mem m).1).1 i
  have hM : derivative_product D z' = C.det * derivative_product D z := by
    unfold derivative_product
    rw [← Matrix.det_mul]
    congr 1
    ext m j
    simp [C, Matrix.mul_apply, (exp_nilpotent_intertiner _ (hc'.mem m).1).2 (D j)]
  refine ⟨left_kernel_of_one_minus_eps, by rw [hM, mul_div_cancel_right₀ _ left_kernel_of_one_minus_eps]; exact determinant_in_subalgebra C hCA, ?_⟩
  set ρ : Fin n → K := fun i => if 0 < a i then z i else 1 with h_rho_def_3
  set ρ' : Fin n → K := fun i => if 0 < a' i then z' i else 1 with h_rho_def
  have denominator_ne_zero_x : grid_point a z = ∏ i, ρ i := prod_filter _ _
  have h_grid_point : grid_point a' z' = ∏ i, ρ' i := prod_filter _ _
  have h_delta_bound_3 : ∀ i, ρ i ≠ 0 := fun i => by
    simp only [h_rho_def_3]; split_ifs
    exacts [(hc.mem i).2, one_ne_zero]
  have h_rho_pos_2 : ∀ i, ρ' i ≠ 0 := fun i => by
    simp only [h_rho_def]; split_ifs
    exacts [(hc'.mem i).2, one_ne_zero]
  have h_rho_eval_nonzero : ∀ i, ρ i ∈ A := fun i => by
    simp only [h_rho_def_3]; split_ifs
    exacts [(hc.mem i).1, one_mem _]
  have hP : ∏ i, z i ^ a i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc.mem i).2
  have hP' : ∏ i, z' i ^ a' i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc'.mem i).2
  have hf := ratio_of_products_in_subalgebra hy hc hc'
  have hf' := ratio_of_products_in_subalgebra hy hc' hc
  have key : ∀ m i, 0 < a' m → δ i (z' m) * ρ i / z' m ∈ A := by
    intro m i ha'
    set E : Derivation k K K := ρ i • δ i with h_e_def_2
    have monic_power_data : ∀ w, E w = ρ i * δ i w := fun w => by simp [h_e_def_2]
    have subalgebra_le_e : ∀ w ∈ A, E w ∈ A := fun w hw => by
      rw [monic_power_data]; exact mul_mem (h_rho_eval_nonzero i) ((exp_nilpotent_intertiner w hw).1 i)
    have log_witness_bound : E (∏ j, z j ^ a j) / ∏ j, z j ^ a j = a i * ρ i / z i := by
      rw [derivation_of_product_formula_discriminant_height_main E z a fun j => (hc.mem j).2, mul_div_cancel_left₀ _ hP]
      simp [monic_power_data, hδ, ite_div]
    have ratio_in_module : (a i : K) * ρ i / z i ∈ A := by
      by_cases hai : 0 < a i
      · have : (a i : K) * ρ i / z i = a i := by
          simp only [h_rho_def_3, hai, ↓reduceIte]; field_simp [(hc.mem i).2]
        rw [this]; exact natCast_mem _ _
      · have : a i = 0 := by omega
        simp [this]
    have hS : ∑ j, (a' j : K) * E (z' j) / z' j ∈ A := by
      have h_leibniz := E.leibniz ((∏ j, z' j ^ a' j) / ∏ j, z j ^ a j) (∏ j, z j ^ a j)
      rw [div_mul_cancel₀ _ hP, smul_eq_mul, smul_eq_mul] at h_leibniz
      have e : ∑ j, (a' j : K) * E (z' j) / z' j = E (∏ j, z j ^ a j) / (∏ j, z j ^ a j) +
          E ((∏ j, z' j ^ a' j) / ∏ j, z j ^ a j) * ((∏ j, z j ^ a j) / ∏ j, z' j ^ a' j) := by
        rw [← mul_div_cancel_left₀ (∑ j, (a' j : K) * E (z' j) / z' j) hP',
          ← derivation_of_product_formula_discriminant_height_main E z' a' fun j => (hc'.mem j).2, h_leibniz]
        field_simp
      rw [e, log_witness_bound]
      exact add_mem ratio_in_module (mul_mem (subalgebra_le_e _ hf) hf')
    have ht := individual_quotient_in_subalgebra hc' (t := fun j => (a' j : K) * E (z' j))
      (fun j => mul_mem (natCast_mem _ _) (subalgebra_le_e _ (hc'.mem j).1)) hS m
    have logHeight_nat_bound : ((a' m : ℕ) : K) ≠ 0 := by
      rw [← map_natCast (algebraMap k K)]
      exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ha'.ne')
    have hinv : ((a' m : ℕ) : K)⁻¹ ∈ A := by
      rw [← map_natCast (algebraMap k K), ← map_inv₀]
      exact Subalgebra.algebraMap_mem _ _
    have e : δ i (z' m) * ρ i / z' m = ((a' m : ℕ) : K)⁻¹ * ((a' m : K) * E (z' m) / z' m) := by
      rw [monic_power_data]; field_simp
    rw [e]
    exact mul_mem hinv ht
  have entry : ∀ m i, (ρ' m)⁻¹ * C m i * ρ i ∈ A := by
    intro m i
    by_cases ha' : 0 < a' m
    · have e : (ρ' m)⁻¹ * C m i * ρ i = δ i (z' m) * ρ i / z' m := by
        simp only [h_rho_def, ha', ↓reduceIte, hC, Matrix.of_apply]; field_simp [(hc'.mem m).2]
      rw [e]; exact key m i ha'
    · simp only [h_rho_def, ha', ↓reduceIte, inv_one, one_mul]
      exact mul_mem (hCA m i) (h_rho_eval_nonzero i)
  have denominator_bound_bound_expression_positivity : derivative_product D z' / grid_point a' z' / (derivative_product D z / grid_point a z) =
      (Matrix.diagonal (fun m => (ρ' m)⁻¹) * C * Matrix.diagonal ρ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hM, denominator_ne_zero_x, h_grid_point,
      prod_inv_distrib]
    have h1 : ∏ i, ρ i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => h_delta_bound_3 i
    have h2 : ∏ i, ρ' i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => h_rho_pos_2 i
    field_simp
  rw [denominator_bound_bound_expression_positivity]
  apply determinant_in_subalgebra
  intro m i
  simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using entry m i

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
