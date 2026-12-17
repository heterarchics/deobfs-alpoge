module

public import Proofs.neron_embedding_fullness

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace approximate_embedding_pairing
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
  [Fintype κ'] {a : ℝ}

section section_start_4
variable {X X' : multiplicative_submultiplicative A σ} {t : X.matrix_bundle Unit} {t' : X'.matrix_bundle Unit}

def equiv_prod (v : ρ → ℤ) (t : X.matrix_bundle Unit) : X.matrix_bundle ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem scalar_mult_expand (v : ρ → ℤ) (t : X.matrix_bundle Unit) :
    equiv_prod v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  funext J; ext j i; simp [equiv_prod, Matrix.mul_apply]

omit [Fintype ρ] in
theorem approximate_embedding.equiv_prod (h : approximate_embedding a X' t' X t) (v : ρ → ℤ) : approximate_embedding a X' (equiv_prod v t') X (equiv_prod v t) := by
  rw [scalar_mult_expand, scalar_mult_expand]; exact h.mul _

theorem subexponential_matrix.equiv_prod (h : subexponential_matrix σ a t) (v : ρ → ℤ) : subexponential_matrix σ a (equiv_prod v t) := by
  rw [scalar_mult_expand]; exact (subexponential_matrix.mul (by simpa using const_cubic_dominated_approximate_embedding_pairing_3 σ 1) (constant_matrix_zero_growth _) h).mono (by simp)

theorem unit_to_rho_relation_lift [DecidableEq ρ] {φ : ℝ} {s : X.matrix_bundle ρ} (h : ∀ j, approximate_embedding a (multiplicative_submultiplicative.top A σ Unit)
    (equiv_prod (X := multiplicative_submultiplicative.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (scalar_matrix σ Unit φ)) X s) :
    approximate_embedding a (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) X s := by
  refine zero_add a ▸ (approximate_embedding.approximation_cong_intro (X := multiplicative_submultiplicative.sigma_family fun _ : ρ => multiplicative_submultiplicative.top A σ Unit) (fun _ => Sigma.fst)
    fun J x _ => ⟨multiplicative_submultiplicative.membership_in_product_family.2 fun _ => mem_top_submodule_lattice_operations_2 _, ?_⟩).trans' (approximate_embedding.sigma_family h)
  funext k
  simp [mulVec_apply_x, pi_indexed_submodule, equiv_prod, diagonal_matrix_entry, Matrix.one_apply, Fintype.sum_sigma, ite_smul]

end section_start_4

theorem zero_relation_scalar_mult_top (v : ρ → ℤ) (φ : ℝ) :
    approximate_embedding 0 (multiplicative_submultiplicative.top A σ Unit) (equiv_prod (X := multiplicative_submultiplicative.top A σ Unit) v (scalar_matrix σ Unit φ)) (multiplicative_submultiplicative.top A σ ρ)
      (scalar_matrix σ ρ φ) := by
  refine ⟨_, constant_matrix_zero_growth (σ := σ) (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ =>
    ⟨mem_top_submodule_lattice_operations_2 _, ?_⟩⟩
  rw [weighted_sum_diagonal_matrix]; funext k; simp [mulVec_apply_x, equiv_prod, diagonal_matrix_entry, mul_smul, smul_comm _ (exp_approx_rational _ _)]

variable {X : κ → multiplicative_submultiplicative A σ} {X' : κ' → multiplicative_submultiplicative A σ} {t : ∀ i, (X i).matrix_bundle Unit} {t' : ∀ i, (X' i).matrix_bundle Unit}

def flat_case_split (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrix_bundle Unit) : (multiplicative_submultiplicative.sigma_family X).matrix_bundle ρ :=
  pi_indexed_submodule fun i => equiv_prod (v · i) (t i)
abbrev product_top_component (ρ : Type) [Fintype ρ] (X : κ → multiplicative_submultiplicative A σ) : multiplicative_submultiplicative A σ := (multiplicative_submultiplicative.sigma_family X).pair_compat (multiplicative_submultiplicative.top A σ ρ)
def shift_join (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrix_bundle Unit) : (product_top_component ρ X).matrix_bundle ρ :=
  fun J => fromCols (flat_case_split v t J) (scalar_matrix σ ρ φ J)

theorem pi_set_membership_characterization {J : ℕ} {x} :
    x ∈ ((product_top_component ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  mem_sub_sup.trans ((and_iff_left (mem_top_submodule_lattice_operations_2 _)).trans multiplicative_submultiplicative.membership_in_product_family)

theorem zero_relation_bundle_construction (φ : ℝ) (v : Matrix ρ κ ℤ) :
    approximate_embedding 0 (multiplicative_submultiplicative.sigma_family X) (flat_case_split v t) (product_top_component ρ X) (shift_join φ v t) := approximate_embedding.zero_left_pair _ _ _ _

theorem zero_relation_top_to_pi (φ : ℝ) (v : Matrix ρ κ ℤ) :
    approximate_embedding 0 (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) (product_top_component ρ X) (shift_join φ v t) := approximate_embedding.zero_right_pair _ _ _ _

theorem zero_relation_fiber_to_pi (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    approximate_embedding 0 (X i) (equiv_prod (v · i) (t i)) (product_top_component ρ X) (shift_join φ v t) :=
  (approximate_embedding.hom_to_matroid X _ i).trans (zero_relation_bundle_construction φ v)

theorem pi_object_satisfies_property (φ : ℝ) (v : Matrix ρ κ ℤ) : normalization_structure (product_top_component ρ X) (shift_join φ v t) :=
  (zero_relation_top_to_pi φ v).int_valuation (top_construction_is_full φ)

theorem sub_one_le_o_pow {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : multiplicative_submultiplicative A σ} {s : Y.matrix_bundle ρ}
    (h : ∀ i, approximate_embedding a (X i) (equiv_prod (v · i) (t i)) Y s) (h' : approximate_embedding a (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) Y s) :
    approximate_embedding a (product_top_component ρ X) (shift_join φ v t) Y s := (approximate_embedding.sigma_family h).pair_compat h'

theorem zero_distance_composed_matrix {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, subexponential_matrix σ c (t i)) (hc : -c ≤ φ) :
    approximate_embedding 0 (product_top_component ρ X) (shift_join φ v t) (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ (-c)) :=
  sub_one_le_o_pow (fun i => ((h i).equiv_prod _).relation_zero_from_condition) ((relation_shift_difference (-c) φ).mono (by linarith))

theorem distance_matrix_product {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → approximate_embedding a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    approximate_embedding a (product_top_component ρ X') (shift_join φ' (v * q) t') (product_top_component ρ X) (shift_join φ v t) := by
  refine sub_one_le_o_pow (fun i' => ?_) (((relation_shift_difference φ φ').mono hφ).trans (zero_relation_top_to_pi φ v))
  rw [show equiv_prod ((v * q) · i') (t' i') = fun J => ∑ i, (q i i' : ℚ) • equiv_prod (v · i) (t' i') J by
    funext J; ext j b
    simp only [equiv_prod, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  refine approximate_embedding.marginalize _ fun i => ?_
  by_cases hq : q i i' = 0
  · simpa [hq] using approximate_embedding.zero_2
  · exact (((approximate_embedding.approximation_cong_scalar (constant_rational_is_exponential σ _) fun _ => rfl).trans' ((h i i' hq).equiv_prod _)).trans
      (zero_relation_fiber_to_pi φ v i)).mono (by simp)

theorem coproduct_distance_pair [DecidableEq ρ] {X : κ ⊕ ρ → multiplicative_submultiplicative A σ} {t : ∀ i, (X i).matrix_bundle Unit} {φ φ' : ℝ}
    (hφ : φ ≤ φ') (v : Matrix ρ κ ℤ)
    (h : ∀ j, approximate_embedding 0 (X (.inr j)) (t (.inr j)) (multiplicative_submultiplicative.top A σ Unit) (scalar_matrix σ Unit φ))
    (h' : ∀ j, approximate_embedding 0 (multiplicative_submultiplicative.top A σ Unit) (scalar_matrix σ Unit φ) (X (.inr j)) (t (.inr j))) :
    approximate_embedding 0 (product_top_component ρ X) (shift_join φ' (fromCols v 1) t) (product_top_component ρ fun i => X (.inl i))
      (shift_join φ v fun i => t (.inl i)) ∧
    approximate_embedding 0 (product_top_component ρ fun i => X (.inl i)) (shift_join φ v fun i => t (.inl i)) (product_top_component ρ X)
      (shift_join φ' (fromCols v 1) t) :=
  ⟨sub_one_le_o_pow (Sum.rec (zero_relation_fiber_to_pi φ v) fun j =>
      (((h j).equiv_prod _).trans (zero_relation_scalar_mult_top _ φ)).trans (zero_relation_top_to_pi φ v))
      (((relation_shift_difference φ φ').mono (by linarith)).trans (zero_relation_top_to_pi φ v)),
    sub_one_le_o_pow (fun k => zero_relation_fiber_to_pi φ' (fromCols v 1) (.inl k))
      (unit_to_rho_relation_lift fun j => ((h' j).equiv_prod _).trans (zero_relation_fiber_to_pi φ' (fromCols v 1) (.inr j)))⟩

theorem invariant_under_unimodular_transform (d : entropy_structure A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    approx_le σ (lub_value d (product_top_component ρ X) (shift_join φ (p * v) t)) (lub_value d (product_top_component ρ X) (shift_join φ v t)) := by
  set P := (Int.castRingHom ℚ).mapMatrix p
  have hP : P * (Int.castRingHom ℚ).mapMatrix p' = 1 := by rw [← map_mul, hp, _root_.map_one]
  have hB : approximate_embedding 0 (product_top_component ρ X) (shift_join φ (p * v) t) (product_top_component ρ X) fun J => P * shift_join φ v t J := by
    refine sub_one_le_o_pow (fun i => ?_) (approximate_embedding.trans ⟨_, constant_matrix_zero_growth (σ := σ)
      ((Int.castRingHom ℚ).mapMatrix p'), .of_forall fun J x _ => ⟨mem_top_submodule_lattice_operations_2 _, ?_⟩⟩
      ((zero_relation_top_to_pi φ v).mul fun _ => P))
    · rw [show equiv_prod ((p * v) · i) (t i) = fun J => P * equiv_prod (v · i) (t i) J by
        funext J; ext j b; simp [P, equiv_prod, Matrix.mul_apply, Finset.sum_mul, mul_assoc]]
      exact (zero_relation_fiber_to_pi φ v i).mul _
    · rw [tensor_action_mul, weighted_sum_diagonal_matrix, weighted_sum_diagonal_matrix, _root_.map_smul, ← tensor_action_mul, hP, matrix_vec_mul_one]
  refine (hB.zero_shift_dominance d (pi_object_satisfies_property φ _)).trans fun ε hε => ?_
  filter_upwards [pi_object_satisfies_property (t := t) φ v, u_eventually_positive_approximate_embedding_pairing σ] with J left_kernel_of_one_minus_eps pos
  have hd : P.det = 1 := by rw [← RingHom.map_det, det, _root_.map_one]
  simp only [lub_value, d.left_multiplication_log_det_shift ((product_top_component ρ X).word J) left_kernel_of_one_minus_eps (hd ▸ one_ne_zero), hd]
  simp; positivity

theorem block_matrix_decomposition_approximate_embedding_pairing_3 (d : entropy_structure A) {X : κ ⊕ κ' → multiplicative_submultiplicative A σ} (t : ∀ i, (X i).matrix_bundle Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    lub_value d (product_top_component (ρ ⊕ ρ') X) (shift_join φ (fromBlocks v w 0 v') t) J =
      lub_value d ((product_top_component ρ fun i => X (.inl i)).pair_compat (product_top_component ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (shift_join φ v (fun i => t (.inl i)) J) (fromCols (flat_case_split w (fun i => t (.inr i)) J) 0) 0
          (shift_join φ v' (fun i => t (.inr i)) J)) J := by
  let f : ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ') →
      (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ')
    | .inl (.inl ⟨k, b⟩) => .inl ⟨.inl k, b⟩ | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl ⟨k, b⟩) => .inl ⟨.inr k, b⟩ | .inr (.inr j) => .inr (.inr j)
  let g : (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ') →
      ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ')
    | .inl ⟨.inl k, b⟩ => .inl (.inl ⟨k, b⟩) | .inl ⟨.inr k, b⟩ => .inr (.inl ⟨k, b⟩)
    | .inr (.inl j) => .inl (.inr j) | .inr (.inr j) => .inr (.inr j)
  let e : _ ≃ _ := ⟨f, g, by rintro ((⟨_, _⟩ | _) | (⟨_, _⟩ | _)) <;> rfl,
    by rintro (⟨_ | _, _⟩ | _ | _) <;> rfl⟩
  refine dominant_weight_invariance_under_equiv d e (good_closed_under_sum_type ((product_top_component ρ _).word J) ((product_top_component ρ' _).word J)) (fun x => ?_) ?_
  · rw [pi_set_membership_characterization, mem_sub_sup, pi_set_membership_characterization, pi_set_membership_characterization]
    exact ⟨fun h => ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, fun h => Sum.rec h.1 h.2⟩
  · rintro (k | k) ((⟨c, b⟩ | j) | (⟨c, b⟩ | j)) <;>
      simp [e, f, shift_join, flat_case_split, pi_indexed_submodule, equiv_prod, diagonal_matrix_entry] <;> split_ifs <;> simp_all

end approximate_embedding_pairing
end entropy_decomposition_determinant
