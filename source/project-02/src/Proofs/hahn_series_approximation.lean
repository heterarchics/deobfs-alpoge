import Proofs.separability_criterion
import Proofs.hahn_series_construction

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

def ring_hom_from_pq {P : Type} (S : Subalgebra ℂ (P → ℂ)) (p : P) : S →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom

theorem root_in_ring_membership (teichmuller_rep_eval : bundled_prop_structure_with_evaluation_and_reduction) {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations ℂ g} (hC : C.good_hypotheses) (i : Fin g) : inv_sq C i ∈ triple_from_pair C.ring :=
  ((teichmuller_rep_eval g C hC).2.1 _).2 (by simp [(teichmuller_rep_eval g C hC).1])

theorem eigenform_decomposition_span (e : core_hypotheses_bundle) (teichmuller_rep_eval : bundled_prop_structure_with_evaluation_and_reduction) (du : valuation_implication_chain) {g : ℕ} (hg : 0 < g) {P : Type}
    (S : Subalgebra ℂ (P → ℂ)) {G : Finset ℕ} {C : P → step_function_structure_matrix_step_filtration_foundations ℂ g}
    (hC : ∀ p, (C p).good_hypotheses ∧ (C p).sub_equiv_mapped_inductive ∧ (C p).cardinality_delta_norm_bounds = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S) :
    ∃ (u : P → integral_data (2 * g) (4 * g - 1)) (E : S[X]) (Q : Fin g → S[X]) (N : Fin g → Fin (2 * g) → S[X]),
      (∀ i, (fun p => (u p).1 i) ∈ S) ∧ ∀ p, ∃ (φ f : (C p).ring) (a : Fin g → (C p).ring) (D : ℂ[X]),
        quadratic_extension_data φ f (u p) ∧ (∀ i, multiplicative_homomorphism_structure φ (a i) D (inv_sq (C p) i)) ∧ (∃ T, E.eval₂ (ring_hom_from_pq S p) T ≠ 0) ∧
        ∀ T, E.eval₂ (ring_hom_from_pq S p) T ≠ 0 → ((u p).F T).Separable ∧ ∀ i, (Q i).eval₂ (ring_hom_from_pq S p) T ≠ 0 ∧
          ∀ w ∈ adjoin_element_of_sequence φ T, (∑ j, (N i j).eval₂ (ring_hom_from_pq S p) T * w f ^ (j : ℕ)) / (Q i).eval₂ (ring_hom_from_pq S p) T =
            w (a i) / D.eval T := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have hS : ∀ F : P → ℂ, F ∈ S := fun F => Subsingleton.elim 0 F ▸ S.zero_mem
    exact ⟨isEmptyElim, 0, 0, 0, fun _ => hS _, fun p => isEmptyElim p⟩
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, hu₁, hu₂, -, hu⟩ := e.uniform_discriminant g (2 * g) (4 * g - 1) P S G C 0 0 hk le_rfl (by omega)
    (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc (fun _ => S.zero_mem) fun _ => S.zero_mem
  obtain ⟨C₀, hV, is_unit_preserved_under_ring_map⟩ := e.family g P S G C (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc
  obtain rfl : C = fun p => C₀.map (ring_hom_from_pq S p) := funext fun p => (is_unit_preserved_under_ring_map p).symm
  let φ (p : P) : (C₀.map (ring_hom_from_pq S p)).ring := ⟨_, config_element_in_ring _ (2 * g)⟩
  let f (p : P) : (C₀.map (ring_hom_from_pq S p)).ring := ⟨_, config_element_in_ring _ (2 * g + 1)⟩
  have intertwining_structured_decomposition_partition_3 : ∀ p, quadratic_extension_data (φ p) (f p) (u p) := fun p =>
    (hu p (φ p) (f p) (by simp [shift, φ]) (by simp [shift, f]) _).2 rfl
  let b : Fin (4 * g - 1) → S := fun i => ⟨_, hu₂ i⟩
  let D : S[X] := X ^ (4 * g - 1) + ∑ i, Polynomial.C (b i) * X ^ (i : ℕ)
  have hD : ∀ p, D.map (ring_hom_from_pq S p) = pad_with_N (u p).2 := fun p => by
    simp only [D, pad_with_N, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    rfl
  have hA := fun p => e.subalgebra_genus_properties_2.1 g _ (hC p).1
  have hrep : ∀ i p, ∃ a, multiplicative_homomorphism_structure (φ p) a (D.map (ring_hom_from_pq S p)) (inv_sq (C₀.map (ring_hom_from_pq S p)) i) := fun i p =>
    ((du _ g _ (φ p) (f p) _ (hA p) hk (intertwining_structured_decomposition_partition_3 p).1 (intertwining_structured_decomposition_partition_3 p).2.1).1 (root_in_ring_membership teichmuller_rep_eval (hC p).1 i).2).1 _
      (hD p ▸ (intertwining_structured_decomposition_partition_3 p).2.2.2)
  choose a ha using hrep
  have hunit : IsUnit ((2 * g : ℕ) : S) := by
    rw [← map_natCast (algebraMap ℂ S)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hk.ne')).map _
  have hinj : ∀ r, (∀ p, ring_hom_from_pq S p r = 0) → r = 0 := fun r hr => Subtype.ext (_root_.funext hr)
  choose a₀ hmem hlift using fun i => hahn_series_coefficient_descent e.lattice_reduction_axioms hinj hV hunit D i φ (a i) (fun p => (hC p).2.1.1) (ha i)
  obtain ⟨c, -, hF⟩ := e.resultant_chain_conclusion g (2 * g) (4 * g - 1) hk
  choose I Q N hQ using fun i => hF S C₀ _ _ (fun _ => a₀ i) hV (config_element_in_ring _ _) (config_element_in_ring _ _)
    (f_k_weierstrass e.lattice_reduction_axioms hV le_rfl) (f_k_weierstrass e.lattice_reduction_axioms hV (Nat.le_succ _)) fun _ => hmem i
  obtain ⟨E, hE⟩ := separability_polynomial_criterion hk fun i => (⟨_, hu₁ i⟩ : S)
  refine ⟨u, E * D, fun i => Q i * D, fun i => N i ⟨0, hk⟩, hu₁, fun p => ?_⟩
  obtain ⟨hsep, total_coeff_degree⟩ := (e.disc_and_sep _ g _ (φ p) (f p) (hA p) hk (intertwining_structured_decomposition_partition_3 p).1 (intertwining_structured_decomposition_partition_3 p).2.1).2.2.2 _ (u p) (intertwining_structured_decomposition_partition_3 p).2.2.1
  have h_k_exists := fun T => hE (ring_hom_from_pq S p) _ (u p) T rfl (total_coeff_degree T).2.1
  refine ⟨φ p, f p, fun i => a i p, _, intertwining_structured_decomposition_partition_3 p, fun i => ha i p, ?_, fun T hT => ?_⟩
  · obtain ⟨T, hT, hT'⟩ := (hsep.and
      ((pad_with_N (u p).2).finite_setOfPred_isRoot (coeff_vec_monic _).ne_zero).compl_mem_cofinite).exists
    refine ⟨T, ?_⟩
    rw [eval₂_mul, ← eval_map (p := D), hD]
    exact mul_ne_zero ((h_k_exists T).2 hT) hT'
  · rw [eval₂_mul, mul_ne_zero_iff, h_k_exists] at hT
    refine ⟨hT.1, fun i => ?_⟩
    obtain ⟨-, h0, hw⟩ := hQ i (ring_hom_from_pq S p) (φ p) (f p) (fun _ => a i p) (u p) rfl rfl (fun _ => hlift i p) (intertwining_structured_decomposition_partition_3 p) T hT.1
    rw [eval₂_mul]
    refine ⟨mul_ne_zero h0 hT.2, fun w hw' => ?_⟩
    rw [← hw w hw', mul_div_mul_left _ _ h0, eval_map]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
