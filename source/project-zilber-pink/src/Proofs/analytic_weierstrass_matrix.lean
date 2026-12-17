import Proofs.analytic_interpolation_path
import Proofs.symmetric_matrix_foundation_2

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.C
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses matrix_quadratic_form_bounds.noetherian_fiberwise_analysis matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.vanishing_ideal_cone_geometry Matrix MvPolynomial Filter Topology
variable {g : ℕ}

def cyclic_vector_property_cartan_subalgebra_spectral (n : ℕ) (A : upper_triangle_function g → Matrix (doubled_fin g) (doubled_fin g) ℂ) : Prop :=
  ∀ i j, ∃ P : MvPolynomial (finset_inr_univ g) ℂ, P.totalDegree ≤ n ∧ ∀ z, A z i j = eval z P

theorem cyclic_vector_property_cartan_subalgebra_spectral.ring_hom_agreement_on_vanishing_elements (n : ℕ) (A : Matrix (doubled_fin g) (doubled_fin g) ℂ) : cyclic_vector_property_cartan_subalgebra_spectral n fun _ : upper_triangle_function g => A := fun i j => ⟨C (A i j), by simp, by simp⟩

theorem cyclic_vector_property_cartan_subalgebra_spectral.sub_2 {n : ℕ} {A B : upper_triangle_function g → Matrix (doubled_fin g) (doubled_fin g) ℂ} (h : cyclic_vector_property_cartan_subalgebra_spectral n A) (h' : cyclic_vector_property_cartan_subalgebra_spectral n B) : cyclic_vector_property_cartan_subalgebra_spectral n fun z => A z - B z :=
  fun i j => by
    obtain ⟨P, a, b⟩ := h i j
    obtain ⟨Q, c, d⟩ := h' i j
    exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le a c), fun z => by simp [b, d]⟩

theorem cyclic_vector_property_cartan_subalgebra_spectral.mul {n m : ℕ} {A B : upper_triangle_function g → Matrix (doubled_fin g) (doubled_fin g) ℂ} (h : cyclic_vector_property_cartan_subalgebra_spectral n A) (h' : cyclic_vector_property_cartan_subalgebra_spectral m B) :
    cyclic_vector_property_cartan_subalgebra_spectral (n + m) fun z => A z * B z := fun i j => by
  choose P a b using h i
  choose Q c d using fun k => h' k j
  exact ⟨∑ k, P k * Q k, totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (add_le_add (a k) (c k)),
    fun z => by simp [Matrix.mul_apply, b, d]⟩

theorem one_analytic_weierstrass : cyclic_vector_property_cartan_subalgebra_spectral 1 fun z : upper_triangle_function g => lie_ideal_dimension_bounds (sym z) := by
  rintro (i | i) (j | j)
  exacts [⟨C ((1 : triplet_structure g) i j), by simp, by simp [lie_ideal_dimension_bounds]⟩, ⟨-X (property_R_monotone_with_params i j), by simp, by simp [lie_ideal_dimension_bounds, sym_apply_via_unordered_pair]⟩,
    ⟨0, by simp, by simp [lie_ideal_dimension_bounds]⟩, ⟨0, by simp, by simp [lie_ideal_dimension_bounds]⟩]

theorem cyclic_vector_property_cartan_subalgebra_spectral.scaled_cardinality {A Y B : upper_triangle_function g → Matrix (doubled_fin g) (doubled_fin g) ℂ} (h1 : cyclic_vector_property_cartan_subalgebra_spectral 1 A) (h2 : cyclic_vector_property_cartan_subalgebra_spectral 2 Y) (h3 : cyclic_vector_property_cartan_subalgebra_spectral 1 B) (k : doubled_fin g × doubled_fin g) :
    ∃ c : doubled_fin_pair g → MvPolynomial (finset_inr_univ g) ℂ, (∀ e, (c e).totalDegree ≤ 4) ∧
      ∀ d z, (A z * twisted_product_property d (Y z) * B z) k.1 k.2 = ∑ e, d e * eval z (c e) := by
  choose P a b using h1
  choose Q c d using h2
  choose R e f using h3
  refine ⟨fun u => P k.1 u.1.1 * Q u.2.1 u.2.2 * R u.1.2 k.2, fun u => (totalDegree_mul _ _).trans (add_le_add
    ((totalDegree_mul _ _).trans (add_le_add (a _ _) (c _ _))) (e _ _)), fun w z => ?_⟩
  have : ∀ i j, twisted_product_property w (Y z) i j = ∑ q : doubled_fin g × doubled_fin g, w ((i, j), q) * Y z q.1 q.2 := fun _ _ => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, this, Finset.mul_sum, Finset.sum_mul, map_mul, ← b, ← d, ← f]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem valuation_comap_le : ∃ c : doubled_fin_pair g ⊕ doubled_fin_pair g ⊕ doubled_fin_pair g → doubled_fin_pair g → MvPolynomial (finset_inr_univ g) ℂ, (∀ l e, (c l e).totalDegree ≤ 4) ∧
    ∀ d z, (∀ l, ∑ e, d e * eval z (c l e) = 0) ↔ peirce_condition (twisted_product_property d) (lie_ideal_dimension_bounds (sym z)) := by
  have a1 := one_analytic_weierstrass (g := g)
  have a2 := (cyclic_vector_property_cartan_subalgebra_spectral.ring_hom_agreement_on_vanishing_elements 1 1).sub_2 a1
  choose pair_relation_def d0 h0 using fun k : doubled_fin_pair g => a1.scaled_cardinality ((cyclic_vector_property_cartan_subalgebra_spectral.ring_hom_agreement_on_vanishing_elements 2 (single k.1.1 k.1.2 1)).sub_2
    ((a1.mul (cyclic_vector_property_cartan_subalgebra_spectral.ring_hom_agreement_on_vanishing_elements 0 (single k.1.1 k.1.2 1))).mul a2)) a2 k.2
  choose bad_reduction_condition d1 h1 using fun k : doubled_fin_pair g => a1.scaled_cardinality ((a2.mul (cyclic_vector_property_cartan_subalgebra_spectral.ring_hom_agreement_on_vanishing_elements 0 (single k.1.1 k.1.2 1))).mul a1) (cyclic_vector_property_cartan_subalgebra_spectral.ring_hom_agreement_on_vanishing_elements 1 1) k.2
  choose galois_root_adjoin d2 h2 using fun k : doubled_fin_pair g => (cyclic_vector_property_cartan_subalgebra_spectral.ring_hom_agreement_on_vanishing_elements 1 1).scaled_cardinality ((a2.mul (cyclic_vector_property_cartan_subalgebra_spectral.ring_hom_agreement_on_vanishing_elements 0 (single k.1.1 k.1.2 1))).mul a1) a2 k.2
  refine ⟨Sum.elim pair_relation_def (Sum.elim bad_reduction_condition galois_root_adjoin), by rintro (l | l | l); exacts [d0 l, d1 l, d2 l], fun d z => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ← h0, ← h1, ← h2, Matrix.mul_one, Matrix.one_mul]
  rw [stabilizer_char _ _ (embed_upper_left_neg_mul_self _ _)]
  generalize lie_ideal_dimension_bounds (sym z) = U
  refine ⟨fun h => matrix_property_by_entrywise_induction _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q =>
    ⟨Matrix.ext fun i j => h.1 (q, i, j), Matrix.ext fun i j => h.2.1 (q, i, j), Matrix.ext fun i j => h.2.2 (q, i, j)⟩,
    fun h => ⟨fun k => congrFun₂ (h _).1 _ _, fun k => congrFun₂ (h _).2.1 _ _, fun k => congrFun₂ (h _).2.2 _ _⟩⟩
  · rw [show Y + Y' - U * (Y + Y') * (1 - U) = (Y - U * Y * (1 - U)) + (Y' - U * Y' * (1 - U)) by noncomm_ring]
    simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
  · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero, and_self]

end approximation_growth_bounds.C
