import Proofs.harmonic_transfer_structure

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

open MvPolynomial Matrix matrix_quadratic_forms_2

namespace conjunction_implies_main

variable {g M : ℕ}

def surjection_to_permutation (S : phase_map_structure_matrix_quadratic_forms_2 g M) : Equiv.Perm (derivation_rank_kernel_structure g M) :=
  Equiv.ofBijective S.map ⟨Finite.injective_iff_surjective.mpr S.surjective, S.surjective⟩

def product_equivariance_map_phase_determinant_factorization (σ : Equiv.Perm (derivation_rank_kernel_structure g M)) (π : Equiv.Perm (even_indexed_pair_type g M)) (n D : ℕ) :
    Equiv.Perm ((Fin n → derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) ×
      (Fin D → Fin n × (Fin g → even_indexed_pair_type g M) × Fin g)) :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr σ σ))
    (Equiv.arrowCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) π) (Equiv.refl _))))

def weighted_phase_determinant (S : phase_map_structure_matrix_quadratic_forms_2 g M) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (q : (Fin g → even_indexed_pair_type g M) × Fin g) : ℂ :=
  (∏ i ∈ Finset.univ.erase q.2, κ * S.phase (q.1 i).1) * A.det

def phase_product (S : phase_map_structure_matrix_quadratic_forms_2 g M) (q : (Fin g → even_indexed_pair_type g M) × Fin g) : ℂ :=
  ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1

def composite_phase_product (S : phase_map_structure_matrix_quadratic_forms_2 g M) {n D : ℕ} (q : (Fin n → derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) ×
    (Fin D → Fin n × (Fin g → even_indexed_pair_type g M) × Fin g)) : ℂ :=
  (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) * ∏ i, phase_product S (q.2 i).2

variable {S : phase_map_structure_matrix_quadratic_forms_2 g M} {Ω W : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {A : Matrix (Fin g) (Fin g) ℂ}
  {π : Equiv.Perm (even_indexed_pair_type g M)}

theorem matrix_factorization_identity_phase_determinant_factorization (h : matrix_transfer_structure S Ω W κ A) (E : Fin g → derivation_rank_kernel_structure g M) :
    (of fun i j => rational_point_lattice_term {j} M Ω 0 (E i)) =
      diagonal (fun i => κ * S.phase (E i)) * (of fun i j => rational_point_lattice_term {j} M W 0 (S.map (E i))) * A := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [diagonal_mul]
  simp only [of_apply, h.gradient, mul_apply, Finset.mul_sum, mul_assoc]

theorem quartic_power_scaling (h : matrix_transfer_structure S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (E : Fin g → even_indexed_pair_type g M) :
    evaluated_family M Ω E ^ 4 =
      κ ^ (4 * (g + 2)) * ((∏ i, S.phase (E i).1) * evaluated_family M W (π ∘ E)) ^ 4 := by
  have hW : evaluated_family M W (π ∘ E) = (of fun i j => rational_point_lattice_term {j} M W 0 (S.map (E i).1)).det := by
    simp only [evaluated_family, determinant_of_column_matrix, Function.comp_apply, hπ]
  have sym_implies : evaluated_family M Ω E = (of fun i j => rational_point_lattice_term {j} M Ω 0 (E i).1).det := rfl
  rw [hW, sym_implies, matrix_factorization_identity_phase_determinant_factorization h fun i => (E i).1, det_mul, det_mul, det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linear_combination (κ ^ g * (∏ i, S.phase (E i).1) *
    (of fun i j => rational_point_lattice_term {j} M W 0 (S.map (E i).1)).det) ^ 4 * h.det

theorem polynomial_evaluation_identity_phase_determinant_factorization (h : matrix_transfer_structure S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (q : (Fin g → even_indexed_pair_type g M) × Fin g) :
    aeval (fun j => ∑ i, X i * C (A i j)) (modified_matrix_determinant Ω q) =
      C (weighted_phase_determinant S κ A q) * modified_matrix_determinant W (π ∘ q.1, q.2) := by
  obtain ⟨E, r⟩ := q
  have h_matrix_def : (aeval (R := ℂ) fun j => ∑ i, X i * C (A i j)).mapMatrix
      ((of fun i l => C (eval_even_pair Ω (E i) l)).updateRow r fun l => X l) =
      diagonal (Function.update (fun i => C (κ * S.phase (E i).1)) r 1) *
        (of fun i l => C (eval_even_pair W ((π ∘ E) i) l)).updateRow r (fun l => X l) * A.map C := by
    rw [Matrix.mul_assoc]
    refine Matrix.ext fun i l => ?_
    rw [diagonal_mul]
    rcases eq_or_ne i r with rfl | hi
    · simp [updateRow_self, mul_apply]
    · simp [updateRow_ne hi, mul_apply, Function.update_of_ne hi, eval_even_pair, h.gradient, hπ,
        map_sum, Finset.mul_sum, mul_assoc]
  simp only [modified_matrix_determinant]
  rw [AlgHom.map_det, h_matrix_def, det_mul, det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ r),
    Finset.sdiff_singleton_eq_erase, ← RingHom.mapMatrix_apply, ← RingHom.map_det, weighted_phase_determinant, map_mul,
    map_prod]
  ring

theorem phase_determinant_power_identity (h : matrix_transfer_structure S Ω W κ A) (q : (Fin g → even_indexed_pair_type g M) × Fin g) :
    weighted_phase_determinant S κ A q ^ 4 = κ ^ (4 * (g + 1)) * phase_product S q ^ 4 := by
  have hg : g = (g - 1) + 1 := by have := q.2.isLt; omega
  have hcard : (Finset.univ.erase q.2).card = g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [weighted_phase_determinant, phase_product, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have z_sub_x_ne_zero : κ ^ (4 * (g + 1)) = κ ^ (4 * (g - 1)) * κ ^ 8 := by
    rw [← pow_add]
    congr 1
    omega
  rw [z_sub_x_ne_zero]
  linear_combination (κ ^ (g - 1) * ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1) ^ 4 * h.det

theorem product_evaluation_scaling (h_linear_map : ∀ c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M, IsLinearMap ℂ (shifted_eval_sum W c)) (h : matrix_transfer_structure S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) {ι : Type} (t : Finset ι)
    (F : ι → (Fin g → even_indexed_pair_type g M) × Fin g) :
    shifted_eval_sum Ω c (∏ i ∈ t, modified_matrix_determinant Ω (F i)) =
      κ ^ 2 * (S.phase c.1 * S.phase c.2) * (∏ i ∈ t, weighted_phase_determinant S κ A (F i)) *
        shifted_eval_sum W (S.map c.1, S.map c.2) (∏ i ∈ t, modified_matrix_determinant W (π ∘ (F i).1, (F i).2)) := by
  rw [h.harmonic, map_prod]
  simp only [polynomial_evaluation_identity_phase_determinant_factorization h hπ]
  rw [Finset.prod_mul_distrib, ← map_prod, ← smul_eq_C_mul, (h_linear_map _).map_smul, smul_eq_mul]
  ring

theorem nested_power_scaling (h_linear_map : ∀ c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M, IsLinearMap ℂ (shifted_eval_sum W c)) (h : matrix_transfer_structure S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) {n D : ℕ} (q : (Fin n → derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) ×
      (Fin D → Fin n × (Fin g → even_indexed_pair_type g M) × Fin g)) :
    product_over_groups Ω q ^ 4 = κ ^ (4 * (D * (g + 1) + 2 * n)) *
      (composite_phase_product S q * product_over_groups W (product_equivariance_map_phase_determinant_factorization (surjection_to_permutation S) π n D q)) ^ 4 := by
  have hW : product_over_groups W (product_equivariance_map_phase_determinant_factorization (surjection_to_permutation S) π n D q) = ∏ j, shifted_eval_sum W
      (S.map (q.1 j).1, S.map (q.1 j).2) (∏ i with (q.2 i).1 = j, modified_matrix_determinant W (π ∘ (q.2 i).2.1, (q.2 i).2.2)) := by
    rfl
  rw [hW, product_over_groups, Finset.prod_congr rfl fun j _ => product_evaluation_scaling h_linear_map h hπ (q.1 j)
    (Finset.univ.filter fun i => (q.2 i).1 = j) fun i => (q.2 i).2, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_fiberwise]
  have hA : (∏ j : Fin n, κ ^ 2 * (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 =
      κ ^ (8 * n) * (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hB : (∏ i, weighted_phase_determinant S κ A (q.2 i).2) ^ 4 = κ ^ (4 * (g + 1) * D) * (∏ i, phase_product S (q.2 i).2) ^ 4 := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ => phase_determinant_power_identity h (q.2 i).2,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
    ring
  rw [composite_phase_product, mul_pow, mul_pow, hA, hB]
  ring

end conjunction_implies_main

open conjunction_implies_main in
theorem namespace_declaration_admissible_structure_main_existence : conjunction_implies_main := by
  intro h_intro_119 h_intro_37 g M hM h4
  refine ⟨fun T => ?_, fun n D T => ?_⟩
  · obtain ⟨S, π, hπ, hT⟩ := h_intro_119 g M hM h4 T
    refine ⟨S, Equiv.arrowCongr (Equiv.refl _) π, fun E => ∏ i, S.phase (E i).1, fun E => ?_,
      fun Ω W κ sym_implies hW hG => ?_⟩
    · simp [← Finset.prod_pow, S.root_of_unity_inner_product]
    · obtain ⟨A, hA⟩ := hT Ω W κ sym_implies hW hG
      exact ⟨hA.null, fun E => quartic_power_scaling hA hπ E⟩
  · obtain ⟨S, π, hπ, hT⟩ := h_intro_119 g M hM h4 T
    refine ⟨S, product_equivariance_map_phase_determinant_factorization (surjection_to_permutation S) π n D, composite_phase_product S, fun q => ?_, fun Ω W κ sym_implies hW hG => ?_⟩
    · simp [composite_phase_product, phase_product, mul_pow, ← Finset.prod_pow, S.root_of_unity_inner_product]
    · obtain ⟨A, hA⟩ := hT Ω W κ sym_implies hW hG
      exact ⟨hA.null, fun q => nested_power_scaling (fun c => (h_intro_37 g M W c hW).1) hA hπ q⟩

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
