module

public import Proofs.node_separation_polynomial
public import Proofs.unipotent_trunc_matrix_id
public import Proofs.coeff_vector_degree_bound

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.iterative_intersection_lifted_coefficients.polynomial_truncation_partial_fractions

open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial
open entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 hiding X

section Poly

def application (i : ℕ) (f : ℚ[X]) : ℚ[X] := ∑ r : Fin i, C (f.coeff r) * X ^ (r : ℕ)

theorem truncation_coefficient_formula_polynomial_truncation_partial_fractions (i : ℕ) (f : ℚ[X]) (d : ℕ) : (application i f).coeff d = if d < i then f.coeff d else 0 := by
  simp only [application, finset_sum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨d, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'
      exact hb (Fin.ext h'.symm)
    · simp
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]
    intro h'
    exact h (h' ▸ r.isLt)

theorem truncation_degree_bound (i : ℕ) (f : ℚ[X]) : (application i f).degree < i := degree_sum_fin_lt _

theorem truncation_nat_degree_bound (i : ℕ) (f : ℚ[X]) : (application i f).natDegree ≤ i - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro r _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := r.isLt; omega)

theorem truncation_divisibility (i : ℕ) (f : ℚ[X]) : X ^ i ∣ f - application i f := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, truncation_coefficient_formula_polynomial_truncation_partial_fractions, if_pos hd, sub_self]

theorem root_shift_divisibility {i : ℕ} {g : ℚ[X]} (a : ℚ) (h : X ^ i ∣ g) :
    (X - C a) ^ i ∣ g.comp (X - C a) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.comp (X - C a), by rw [mul_comp, X_pow_comp]⟩

theorem truncation_composition_divisibility {i : ℕ} (a : ℚ) (P q : ℚ[X])
    (hq : ∀ j < i, (q * P.comp (X + C a) ^ i).coeff j = if j = 0 then 1 else 0) (c : ℕ) :
    (X - C a) ^ i ∣ (application i (q * application i ((X + C a) ^ c))).comp (X - C a) * P ^ i - X ^ c := by
  have h1 : X ^ i ∣ q * P.comp (X + C a) ^ i - 1 := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, hq d hd, coeff_one]
    simp
  have h2 := truncation_divisibility i (q * application i ((X + C a) ^ c))
  have h3 := truncation_divisibility i ((X + C a) ^ c)
  have h4 : X ^ i ∣ application i (q * application i ((X + C a) ^ c)) * P.comp (X + C a) ^ i - (X + C a) ^ c := by
    have e : application i (q * application i ((X + C a) ^ c)) * P.comp (X + C a) ^ i - (X + C a) ^ c =
        application i ((X + C a) ^ c) * (q * P.comp (X + C a) ^ i - 1) - ((X + C a) ^ c - application i ((X + C a) ^ c))
          - (q * application i ((X + C a) ^ c) - application i (q * application i ((X + C a) ^ c))) * P.comp (X + C a) ^ i := by
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right h1 _) h3) (dvd_mul_of_dvd_left h2 _)
  have h5 := root_shift_divisibility a h4
  have e2 : (X + C a).comp (X - C a) = X := by simp
  simpa only [sub_comp, mul_comp, pow_comp, comp_assoc, e2, comp_X] using h5

theorem product_divisibility_partial_fractions {k : ℕ} (a : Fin k → ℚ) (ha : Function.Injective a) {s i : ℕ} (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0) (c : ℕ) :
    (∏ w, (X - C (a w))) ^ (s + i) ∣ ∑ v, (X - C (a v)) ^ s *
        (application i (q v * application i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
        (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) - (∏ w, (X - C (a w))) ^ s * X ^ c := by
  have hL : (∏ w, (X - C (a w))) ^ (s + i) = ∏ w, (X - C (a w)) ^ (s + i) :=
    (Finset.prod_pow _ _ _).symm
  rw [hL]
  refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ((pairwise_coprime_X_sub_C ha) hxy).pow)
    fun v _ => ?_
  obtain ⟨t, ht⟩ := truncation_composition_divisibility (a v) (∏ w ∈ Finset.univ.erase v, (X - C (a w))) (q v) (hq v) c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_sub_right_comm]
  refine dvd_add ⟨(∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ s * t, ?_⟩
    (Finset.dvd_sum fun w hw => ?_)
  · rw [← Finset.mul_prod_erase Finset.univ (fun w => X - C (a w)) (Finset.mem_univ v)]
    rw [mul_pow, pow_add, pow_add]
    linear_combination ((X - C (a v)) ^ s * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ s) * ht
  · apply Dvd.dvd.mul_left
    apply pow_dvd_pow_of_dvd
    exact Finset.dvd_prod_of_mem (fun w' => X - C (a w'))
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hw).symm, Finset.mem_univ v⟩)

theorem partial_fraction_modular_identity {k : ℕ} (hk : 0 < k) (a : Fin k → ℚ) (ha : Function.Injective a) {s i : ℕ}
    (hsi : 0 < s + i) (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0) (c : ℕ) :
    ∑ v, (X - C (a v)) ^ s * (application i (q v * application i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
        (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) =
      ((∏ w, (X - C (a w))) ^ s * X ^ c) %ₘ (∏ w, (X - C (a w))) ^ (s + i) := by
  have hm : (∏ w, (X - C (a w))).Monic := monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)
  have h_nat_degree_bound : ((∏ w, (X - C (a w))) ^ (s + i)).Monic := hm.pow _
  rw [← modByMonic_eq_of_dvd_sub h_nat_degree_bound (product_divisibility_partial_fractions a ha q hq c), (modByMonic_eq_self_iff h_nat_degree_bound).2]
  apply degree_lt_degree
  rw [hm.natDegree_pow, natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  have hb : ∀ v ∈ (Finset.univ : Finset (Fin k)), natDegree ((X - C (a v)) ^ s *
      (application i (q v * application i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
      (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)) ≤ s + i - 1 + (s + i) * (k - 1) := by
    intro v _
    have e1 : ((X - C (a v)) ^ s).natDegree = s := by
      rw [(monic_X_sub_C (a v)).natDegree_pow, natDegree_X_sub_C, mul_one]
    have e2 : ((application i (q v * application i ((X + C (a v)) ^ c))).comp (X - C (a v))).natDegree ≤ i - 1 := by
      rw [natDegree_comp, natDegree_X_sub_C, mul_one]
      exact truncation_nat_degree_bound _ _
    have eval_rename_sum_inr_eq_aeval_map : ((∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)).natDegree = (s + i) * (k - 1) := by
      rw [(monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)).natDegree_pow,
        natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)]
      simp [natDegree_X_sub_C, Finset.card_erase_of_mem]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp [application]
    · calc _ ≤ _ := natDegree_mul_le
        _ ≤ _ := add_le_add natDegree_mul_le le_rfl
        _ ≤ _ := by
          rw [e1, eval_rename_sum_inr_eq_aeval_map]
          generalize (s + i) * (k - 1) = M at *
          omega
  refine (natDegree_sum_le_of_forall_le _ _ hb).trans_lt ?_
  show s + i - 1 + (s + i) * (k - 1) < (s + i) * k
  have h1 : (s + i) * k = (s + i) * (k - 1) + (s + i) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    ring
  rw [h1]
  generalize (s + i) * (k - 1) = M
  omega

theorem composition_expansion {p : ℚ[X]} {R : ℕ} (hp : p.degree < R) (r : ℚ[X]) :
    p.comp r = ∑ j : Fin R, C (p.coeff j) * r ^ (j : ℕ) := by
  conv_lhs => rw [← charpoly_coeff_vector_truncation.poly_eq_coeff_sum hp]
  simp only [sum_comp, mul_comp, C_comp, X_pow_comp]

theorem scaled_truncation_degree_bound (s i : ℕ) (f : ℚ[X]) : (X ^ s * application i f).degree < ((s + i : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro d hd
  rw [coeff_X_pow_mul', truncation_coefficient_formula_polynomial_truncation_partial_fractions]
  split_ifs <;> first | rfl | omega

end Poly

theorem matrix_mul_vecv_entry {α β γ : Type} [Fintype β] (M : Matrix α β ℚ) (N : Matrix β γ ℚ)
    (x : α) (y : γ) : (M * N) x y = (M *ᵥ fun l => N l y) x := rfl

theorem trunc_times_shift_coefficient (a : ℚ) (i e : ℕ) (l : Fin i) (c : Fin e) :
    (trunc ℚ i e * matrix_from_poly_coeffs !![1, a; 0, 1] e) l c = ((X + C a) ^ (c : ℕ)).coeff l := by
  rw [Matrix.mul_apply]
  have hf : ∀ m : Fin e, matrix_from_poly_coeffs !![1, a; 0, 1] e m c = ((X + C a) ^ (c : ℕ)).coeff m := by
    intro m
    simp [matrix_from_poly_coeffs, matrix_row_to_poly]
  simp only [hf, trunc]
  by_cases hle : (l : ℕ) < e
  · rw [Finset.sum_eq_single ⟨l, hle⟩ (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm)), zero_mul])
      (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun b _ => by rw [if_neg (fun h : (l : ℕ) = b => hle (by rw [h]; exact b.isLt)), zero_mul])]
    rw [coeff_eq_zero_of_natDegree_lt]
    exact lt_of_le_of_lt (natDegree_pow_le_of_le _ (natDegree_X_add_C a).le) (by have := c.isLt; omega)

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def partial_fraction_matrix_construction (q : Fin k → ℚ[X]) (i e : ℕ) : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin e) ℚ :=
  Matrix.of fun alg_hom_rename n => (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - i)) i (2 * F.pair_relation_def) *
    poly_coeff_matrix_matrix_step_filtration_foundations (q alg_hom_rename.2) i i * trunc_times_inverse (F.E.g alg_hom_rename.2) i e) alg_hom_rename.1 n

theorem coeff_expansion_identity (q : Fin k → ℚ[X]) (i e : ℕ) (j : Fin (2 * F.pair_relation_def)) (v : Fin k) (c : Fin e) :
    partial_fraction_matrix_construction F q i e (j, v) c =
      (X ^ (2 * F.pair_relation_def - i) * application i (q v * application i ((X + C (F.node v : ℚ)) ^ (c : ℕ)))).coeff j := by
  have hg : F.E.g v = !![1, -(F.node v : ℚ); 0, 1] := by
    rw [F.E.cast v, F.degree_shifted_eq v]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [spectral_character_approximation.arithmetic_geometry_heights.foldr_update, matrix_map_int_to_ring]
  have left_kernel_of_one_minus_eps : (fun l => trunc_times_inverse (F.E.g v) i e l c) =
      charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression i (application i ((X + C (F.node v : ℚ)) ^ (c : ℕ))) := by
    funext l
    rw [hg, additive_combinatorics_sieve.unipotent_inverse_trunc_identity, trunc_times_shift_coefficient]
    simp only [charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression, truncation_coefficient_formula_polynomial_truncation_partial_fractions, if_pos l.isLt]
  have hcol : (fun l => (poly_coeff_matrix_matrix_step_filtration_foundations (q v) i i * trunc_times_inverse (F.E.g v) i e) l c) =
      charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression i (application i (q v * application i ((X + C (F.node v : ℚ)) ^ (c : ℕ)))) := by
    funext l
    rw [matrix_mul_vecv_entry, left_kernel_of_one_minus_eps, charpoly_coeff_vector_truncation.matrix_vec_mul_poly_product _ (truncation_degree_bound _ _)]
    simp only [charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression, truncation_coefficient_formula_polynomial_truncation_partial_fractions, if_pos l.isLt]
  unfold partial_fraction_matrix_construction
  rw [Matrix.of_apply, Matrix.mul_assoc, matrix_mul_vecv_entry, hcol,
    charpoly_coeff_vector_truncation.matrix_vec_mul_poly_product _ (truncation_degree_bound _ _)]
  rfl

theorem determinant_factorization_polynomial_truncation_partial_fractions {i : ℕ} (hi : i ≤ 2 * F.pair_relation_def) (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * ((F.node_polynomial_product_step_function_and_node_energy v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0) (e : ℕ) :
    matrix_map_int_to_ring ℚ (lift F (2 * F.pair_relation_def - i) e) = matrix_map_int_to_ring ℚ F.interpolation_matrix * partial_fraction_matrix_construction F q i e := by
  obtain ⟨a, a_norm_sq⟩ : ∃ a : Fin k → ℚ, a = fun v => (F.node v : ℚ) := ⟨_, rfl⟩
  have hav : ∀ v, (F.node v : ℚ) = a v := fun v => by rw [a_norm_sq]
  have ha : Function.Injective a := by
    intro x y h
    rw [← hav, ← hav] at h
    exact F.inj (by exact_mod_cast h)
  have h_node_poly_prod : ∀ v, (F.node_polynomial_product_step_function_and_node_energy v).map (Int.castRingHom ℚ) = ∏ w ∈ Finset.univ.erase v, (X - C (a w)) := by
    intro v
    simp only [labeled_edge_structure.node_polynomial_product_step_function_and_node_energy, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Int.coe_castRingHom, hav]
  have hPi : F.node_separation_polynomial.map (Int.castRingHom ℚ) = ∏ w, (X - C (a w)) := by
    simp only [labeled_edge_structure.node_separation_polynomial, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Int.coe_castRingHom, hav]
  obtain ⟨s, hs⟩ : ∃ s, 2 * F.pair_relation_def = s + i := ⟨2 * F.pair_relation_def - i, by omega⟩
  have hsub : 2 * F.pair_relation_def - i = s := by omega
  have hk : 0 < k := by have := F.two_le; omega
  have hsi : 0 < s + i := by have := F.h_pair_relation_def; omega
  have hq' : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0 := by
    intro v j hj
    rw [← h_node_poly_prod, ← hav]
    exact hq v j hj
  have h_nat_degree_bound : (F.node_separation_polynomial ^ (2 * F.pair_relation_def)).Monic :=
    (monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _).pow _
  have p_eq_maximal_ideal : ∀ (n : Fin (k * (2 * F.pair_relation_def))) (j : Fin (2 * F.pair_relation_def)) (v : Fin k), matrix_map_int_to_ring ℚ F.interpolation_matrix n (j, v) =
      ((X - C (a v)) ^ (j : ℕ) * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)).coeff n := by
    intro n j v
    have hm : ((X - C (F.node v)) ^ (j : ℕ) * F.node_polynomial_product_step_function_and_node_energy v ^ (2 * F.pair_relation_def)).map (Int.castRingHom ℚ) =
        (X - C (a v)) ^ (j : ℕ) * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) := by
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, h_node_poly_prod, Polynomial.map_sub, map_X,
        map_C, ← hs, eq_intCast, hav]
    rw [← hm, coeff_map]
    rfl
  ext n c
  have hL : matrix_map_int_to_ring ℚ (lift F (2 * F.pair_relation_def - i) e) n c =
      (((∏ w, (X - C (a w))) ^ s * X ^ (c : ℕ)) %ₘ (∏ w, (X - C (a w))) ^ (s + i)).coeff n := by
    have hm : ((F.node_separation_polynomial ^ s * X ^ (c : ℕ)) %ₘ F.node_separation_polynomial ^ (2 * F.pair_relation_def)).map (Int.castRingHom ℚ) =
        ((∏ w, (X - C (a w))) ^ s * X ^ (c : ℕ)) %ₘ (∏ w, (X - C (a w))) ^ (s + i) := by
      rw [map_modByMonic _ h_nat_degree_bound, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
        Polynomial.map_pow, map_X, hPi, hs]
    rw [← hm, coeff_map, ← hsub]
    rfl
  rw [hL, ← partial_fraction_modular_identity hk a ha hsi q hq' (c : ℕ), Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
    finset_sum_coeff]
  refine Finset.sum_congr rfl fun v _ => ?_
  have total_coeff_degree := scaled_truncation_degree_bound s i (q v * application i ((X + C (a v)) ^ (c : ℕ)))
  rw [← hs] at total_coeff_degree
  have hc := composition_expansion total_coeff_degree (X - C (a v))
  rw [mul_comp, X_pow_comp] at hc
  rw [hc, Finset.sum_mul, finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [p_eq_maximal_ideal, coeff_expansion_identity, hav, hsub, mul_assoc, coeff_C_mul, mul_comm]

end spectral_character_approximation.arithmetic_geometry_heights.iterative_intersection_lifted_coefficients.polynomial_truncation_partial_fractions
