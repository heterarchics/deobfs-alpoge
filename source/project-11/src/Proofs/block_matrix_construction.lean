import Mathlib
import Proofs.bivariate_coeff_extraction

noncomputable section

namespace multivariate_polynomial_homogeneous

open Polynomial

section
variable {R : Type} [CommRing R]

def matrix_col_count_a (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def matrix_col_count_b (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def block_matrix_construction_a (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (matrix_col_count_a a N)) R := fun o c =>
  coeff_pair_root_height_bounds_3
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun curry_pair => iterated_wronskian_multivariate_polynomial_homogeneous G (monomial_pair_multivariate_polynomial_homogeneous (fin_to_nat_pair (N - 1) (a * N) curry_pair)))
      (fun option_indexed_sequence => -(G * monomial_pair_multivariate_polynomial_homogeneous (fin_to_nat_pair (2 * N) (2 * a * N) option_indexed_sequence))) c)
    (fin_to_nat_pair (3 * N) (3 * a * N) o)

def block_matrix_construction_b (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (matrix_col_count_b a N)) R := fun o c =>
  coeff_pair_root_height_bounds_3
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun tau_to_symplectic => monomial_pair_multivariate_polynomial_homogeneous (fin_to_nat_pair (N - 1) (a * N) tau_to_symplectic) * G)
      (fun cayley_transform_cayley_transform_exponential => monomial_pair_multivariate_polynomial_homogeneous (fin_to_nat_pair (N - 1) (a * N) cayley_transform_cayley_transform_exponential) * derivative G) c)
    (fin_to_nat_pair (2 * N) (2 * a * N) o)

theorem map_add_cases_distributes {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ)
        c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

theorem commute_map_construction_a {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (block_matrix_construction_a a N G).map φ = block_matrix_construction_a a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, block_matrix_construction_a]
  rw [← coeff_map_ring_hom_multivariate_polynomial_homogeneous]
  erw [map_add_cases_distributes]
  simp only [pseudo_division_alt_commutes_with_ring_hom, monomial_pair_map_id, Polynomial.map_neg, Polynomial.map_mul]

theorem commute_map_construction_b {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ)
    (G : R[X][X]) :
    (block_matrix_construction_b a N G).map φ =
      block_matrix_construction_b a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, block_matrix_construction_b]
  rw [← coeff_map_ring_hom_multivariate_polynomial_homogeneous]
  erw [map_add_cases_distributes]
  simp only [monomial_pair_map_id, Polynomial.map_mul, derivative_map]

theorem mulVec_construction_a_formula (a N : ℕ) (G : R[X][X]) (v : Fin (matrix_col_count_a a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (block_matrix_construction_a a N G).mulVec v o =
      coeff_pair_root_height_bounds_3 (iterated_wronskian_multivariate_polynomial_homogeneous G (fst_of_pair (N - 1) (a * N) (2 * N) (2 * a * N) v) -
          G * snd_of_pair (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (fin_to_nat_pair (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)),
    block_matrix_construction_a a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [block_matrix_construction_a, Fin.addCases_left, Fin.addCases_right, fst_of_pair, snd_of_pair,
    interp_bivariate, pseudo_division_alt_linear_combination, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    coeff_add_multivariate_polynomial_homogeneous, coeff_finset_sum_multivariate_polynomial_homogeneous, coeff_neg_multivariate_polynomial_homogeneous, mul_left_comm G, coeff_smul_const]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

theorem mulVec_construction_b_formula (a N : ℕ) (G : R[X][X])
    (v : Fin (matrix_col_count_b a N) → R) (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (block_matrix_construction_b a N G).mulVec v o =
      coeff_pair_root_height_bounds_3 (fst_of_pair (N - 1) (a * N) (N - 1) (a * N) v * G +
          snd_of_pair (N - 1) (a * N) (N - 1) (a * N) v * derivative G)
        (fin_to_nat_pair (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)),
    block_matrix_construction_b a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [block_matrix_construction_b, Fin.addCases_left, Fin.addCases_right, fst_of_pair,
    snd_of_pair, interp_bivariate, Finset.sum_mul, mul_assoc, coeff_add_multivariate_polynomial_homogeneous, coeff_finset_sum_multivariate_polynomial_homogeneous]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [coeff_smul_const, mul_comm]

end

private theorem derivative_preserves_degree_bound_multivariate_polynomial_homogeneous {R : Type} [CommRing R] {A T : ℕ} {u : R[X][X]}
    (h : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u) : bivariate_degree_bound_multivariate_polynomial_homogeneous (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivative_preserves.2⟩

section
variable {K : Type} [Field K]
variable {a N : ℕ} {G : K[X][X]}

theorem degree_bound_of_minus_G_mul (hG : bivariate_degree_bound_multivariate_polynomial_homogeneous N (a * N) G) {u w : K[X][X]}
    (hu : bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) u) (hw : bivariate_degree_bound_multivariate_polynomial_homogeneous (2 * N) (2 * a * N) w) :
    bivariate_degree_bound_multivariate_polynomial_homogeneous (3 * N) (3 * a * N) (iterated_wronskian_multivariate_polynomial_homogeneous G u - G * w) := by
  have hg := hG.derivative_preserves
  have hu' : bivariate_degree_bound_multivariate_polynomial_homogeneous (2 * N) (2 * a * N) (wronskian_like_multivariate_polynomial_homogeneous G u) :=
    ((hg.mul hu.bidegree_preserved_under_coefficient_derivative).mono (by omega) (by ring_nf; rfl)).sub_2
      ((hG.bidegree_preserved_under_coefficient_derivative.mul hu.derivative_preserves).mono (by omega) (by ring_nf; rfl))
  have hg' : bivariate_degree_bound_multivariate_polynomial_homogeneous (2 * N) (2 * a * N) (wronskian_like_multivariate_polynomial_homogeneous G (derivative G)) :=
    ((hg.mul hg.bidegree_preserved_under_coefficient_derivative).mono (by omega) (by ring_nf; rfl)).sub_2
      ((hG.bidegree_preserved_under_coefficient_derivative.mul hg.derivative_preserves).mono (by omega) (by ring_nf; rfl))
  exact (((hg.mul hu').mono (by omega) (by ring_nf; rfl)).sub_2
    ((hu.mul hg').mono (by omega) (by ring_nf; rfl))).sub_2
      ((hG.mul hw).mono (by omega) (by ring_nf; rfl))

theorem degree_bound_xG_plus_yDerivativeG (hG : bivariate_degree_bound_multivariate_polynomial_homogeneous N (a * N) G) {x y : K[X][X]}
    (hx : bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) x) (hy : bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) y) :
    bivariate_degree_bound_multivariate_polynomial_homogeneous (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (by ring_nf; rfl)).add
    ((hy.mul hG.derivative_preserves).mono (by omega) (by ring_nf; rfl))

theorem kernel_construction_a_characterization (hG : bivariate_degree_bound_multivariate_polynomial_homogeneous N (a * N) G)
    (v : Fin (matrix_col_count_a a N) → K) :
    (block_matrix_construction_a a N G).mulVec v = 0 ↔
      wronskian_divisibility G (fst_of_pair (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (snd_of_pair (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  refine ⟨fun h => sub_eq_zero.mp ?_, fun h => funext fun o => ?_⟩
  · refine bidegree_le_zero_of_all_coeffs_zero (degree_bound_of_minus_G_mul hG (fst_satisfies_pred v)
      (snd_satisfies_pred v)) fun o => ?_
    rw [← mulVec_construction_a_formula, h, Pi.zero_apply]
  · rw [mulVec_construction_a_formula, sub_eq_zero.mpr h, coeff_zero_multivariate_polynomial_homogeneous, Pi.zero_apply]

theorem kernel_construction_b_characterization (hG : bivariate_degree_bound_multivariate_polynomial_homogeneous N (a * N) G)
    (v : Fin (matrix_col_count_b a N) → K) :
    (block_matrix_construction_b a N G).mulVec v = 0 ↔
      fst_of_pair (N - 1) (a * N) (N - 1) (a * N) v * G +
        snd_of_pair (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  refine ⟨fun h => ?_, fun h => funext fun o => ?_⟩
  · refine bidegree_le_zero_of_all_coeffs_zero (degree_bound_xG_plus_yDerivativeG hG (fst_satisfies_pred v)
      (snd_satisfies_pred v)) fun o => ?_
    rw [← mulVec_construction_b_formula, h, Pi.zero_apply]
  · rw [mulVec_construction_b_formula, h, coeff_zero_multivariate_polynomial_homogeneous, Pi.zero_apply]

theorem rank_nullity_matrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

theorem finrank_ge_two_linear_independent_pair {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) :
    2 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)) : Submodule.span K (Set.range ![x, y]) ≤ p)
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

theorem finrank_ge_one_nonzero_element {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end

theorem rank_bounds_main_theorem :
    ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
      bivariate_degree_bound_multivariate_polynomial_homogeneous N (a * N) (G.map (mapRingHom φ)) →
      ((∀ u w : K[X][X], bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) u → bivariate_degree_bound_multivariate_polynomial_homogeneous (2 * N) (2 * a * N) w →
        wronskian_divisibility (G.map (mapRingHom φ)) u w →
          w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
        matrix_col_count_a a N ≤ ((block_matrix_construction_a a N G).map φ).rank + 1) ∧
      (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) u →
        bivariate_degree_bound_multivariate_polynomial_homogeneous (2 * N) (2 * a * N) w →
        wronskian_divisibility (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative
          (G.map (mapRingHom φ))) →
        ((block_matrix_construction_a a N G).map φ).rank + 2 ≤ matrix_col_count_a a N) ∧
      ((∀ x y : K[X][X], bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) x → bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) y →
          x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
        matrix_col_count_b a N ≤ ((block_matrix_construction_b a N G).map φ).rank) ∧
      (∀ x y : K[X][X], bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) x → bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
        ((block_matrix_construction_b a N G).map φ).rank < matrix_col_count_b a N) := by
  intro a N R _ G K _ φ _ hG
  rw [commute_map_construction_a, commute_map_construction_b]
  set H := G.map (mapRingHom φ)
  have h_rank_bound := rank_nullity_matrix (block_matrix_construction_a a N H)
  have h_small_matrix_rank := rank_nullity_matrix (block_matrix_construction_b a N H)
  have alpha_mul_x_zero_iff : ∀ v, v ∈ LinearMap.ker (block_matrix_construction_a a N H).mulVecLin ↔
      wronskian_divisibility H (fst_of_pair (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (snd_of_pair (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, kernel_construction_a_characterization hG]
  have kernel_matrix_existence_matrix_norm_approximation : ∀ v, v ∈ LinearMap.ker (block_matrix_construction_b a N H).mulVecLin ↔
      fst_of_pair (N - 1) (a * N) (N - 1) (a * N) v * H +
        snd_of_pair (N - 1) (a * N) (N - 1) (a * N) v * derivative H = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, kernel_construction_b_characterization hG]
  have hg := derivative_preserves_degree_bound_multivariate_polynomial_homogeneous hG
  set g : Fin (matrix_col_count_a a N) → K :=
    pair_coefficients_multivariate_polynomial_homogeneous (N - 1) (a * N) (2 * N) (2 * a * N) (derivative H) 0
  have h_in_ker : g ∈ LinearMap.ker (block_matrix_construction_a a N H).mulVecLin := by
    refine (alpha_mul_x_zero_iff g).mpr ?_
    rw [fst_pair_roundtrip _ hg, snd_pair_roundtrip _ bidegree_le_zero, wronskian_divisibility,
      pseudo_division_alt_self_is_zero, mul_zero]
  refine ⟨fun h => ?_, fun hd u w hu hw hR kernel_nonzero => ?_, fun h => ?_, fun x y hx hy hxy kernel_nonzero => ?_⟩
  · have hle : LinearMap.ker (block_matrix_construction_a a N H).mulVecLin ≤ K ∙ g := fun v boolean_component_weight => by
      obtain ⟨hw0, c, hc⟩ := h _ _ (fst_satisfies_pred v) (snd_satisfies_pred v) ((alpha_mul_x_zero_iff v).mp boolean_component_weight)
      have e := pair_roundtrip (A := N - 1) (T := a * N) (A' := 2 * N)
        (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← pair_smul_multivariate_polynomial_homogeneous] at e
      exact Submodule.mem_span_singleton.mpr ⟨c, e⟩
    have := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({g} : Set _))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    omega
  · set p : Fin (matrix_col_count_a a N) → K := pair_coefficients_multivariate_polynomial_homogeneous (N - 1) (a * N) (2 * N) (2 * a * N) u w
    have boolean_component_weight : p ∈ LinearMap.ker (block_matrix_construction_a a N H).mulVecLin :=
      (alpha_mul_x_zero_iff p).mpr (by rwa [fst_pair_roundtrip _ hu, snd_pair_roundtrip _ hw])
    have hli : LinearIndependent K ![p, g] := by
      refine linearIndependent_fin2.mpr ⟨fun h0 => hd ?_, fun c hc => ?_⟩
      · exact (pair_injective_multivariate_polynomial_homogeneous hg bidegree_le_zero bidegree_le_zero bidegree_le_zero
          (h0.trans pair_zero_multivariate_polynomial_homogeneous.symm)).1
      · have huw := pair_injective_multivariate_polynomial_homogeneous (hg.bidegree_le_smul c) (bidegree_le_zero.bidegree_le_smul c) hu hw
          ((pair_smul_multivariate_polynomial_homogeneous c _ _).symm.trans hc)
        rcases kernel_nonzero with h | h
        · exact h (huw.2.symm.trans (mul_zero _))
        · exact h c huw.1.symm
    have := finrank_ge_two_linear_independent_pair _ boolean_component_weight h_in_ker hli
    omega
  · have hbot : LinearMap.ker (block_matrix_construction_b a N H).mulVecLin = ⊥ := by
      refine eq_bot_iff.mpr fun v boolean_component_weight => (Submodule.mem_bot K).mpr ?_
      obtain ⟨hx0, hy0⟩ := h _ _ (fst_satisfies_pred v) (snd_satisfies_pred v) ((kernel_matrix_existence_matrix_norm_approximation v).mp boolean_component_weight)
      have e := pair_roundtrip (A := N - 1) (T := a * N) (A' := N - 1)
        (T' := a * N) v
      rw [hx0, hy0, pair_zero_multivariate_polynomial_homogeneous] at e
      exact e.symm
    rw [hbot, finrank_bot] at h_small_matrix_rank
    omega
  · set q : Fin (matrix_col_count_b a N) → K := pair_coefficients_multivariate_polynomial_homogeneous (N - 1) (a * N) (N - 1) (a * N) x y
    have boolean_component_weight : q ∈ LinearMap.ker (block_matrix_construction_b a N H).mulVecLin :=
      (kernel_matrix_existence_matrix_norm_approximation q).mpr (by rwa [fst_pair_roundtrip _ hx, snd_pair_roundtrip _ hy])
    have cons_le_sum_pairs : q ≠ 0 := fun h0 => by
      obtain ⟨rfl, rfl⟩ := pair_injective_multivariate_polynomial_homogeneous hx hy bidegree_le_zero bidegree_le_zero
        (h0.trans pair_zero_multivariate_polynomial_homogeneous.symm)
      simp at kernel_nonzero
    have := finrank_ge_one_nonzero_element _ boolean_component_weight cons_le_sum_pairs
    omega

end multivariate_polynomial_homogeneous
