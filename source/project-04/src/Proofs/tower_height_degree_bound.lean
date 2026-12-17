import Proofs.bounded_degree_family_2
import Proofs.valuation_height_bounds_10
import Proofs.valuation_transcendence_replacement
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.delta_integrality_discriminant.V
open IntermediateField Set Module MvPolynomial derivation_approximation_framework transcendence_main_conjectures.valuation_height_bounds_2_2.W transcendence_main_conjectures.W
open Submodule (span)
open Fintype (card)
open scoped Pointwise
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (monomial_weight : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (f : tangent_space_structure z D)
include lifted_char_poly_eval monomial_weight f
theorem binomial_poly_def (e : adjoin k (range z)) {c : ℕ} (h : H k z c (algebraMap _ K e)) : ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ card σ * c ∧ aeval z Q = algebraMap _ K e := by
  have := f.fin
  have t := valuation_bound_transcendence_basis_replacement.trace_span_power_membership lifted_char_poly_eval monomial_weight f (h := algebraMap _ K e) (N := c) (fun π O _ q => h O fun a => (O.valuation_le_one_iff _).1 (by simpa using q.1 (C a))) fun O d _ => h O d.2
  have n0 : (finrank (adjoin k (range z)) K : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have u := Submodule.smul_mem _ (finrank (adjoin k (range z)) K : k)⁻¹ t
  rw [Algebra.trace_algebraMap, show ((finrank (adjoin k (range z)) K • e : adjoin k (range z)) : K) = (finrank (adjoin k (range z)) K : k) • algebraMap _ K e from
    (map_nsmul (algebraMap (adjoin k (range z)) K) _ e).trans (Nat.cast_smul_eq_nsmul k _ _).symm, inv_smul_smul₀ n0] at u
  obtain ⟨Q, a, b⟩ := transcendence_bounded_freeness.dual_pair_separation.J.pp.1 u
  exact ⟨Q, a, by first | exact b | exact b.symm⟩
theorem rel {s c : ℕ} (hs : finrank (adjoin k (range z)) K ≤ s) {φ θ : K} (phi_is_nonzero : φ ≠ 0) (h1 : H k z c φ) (h2 : H k z c (φ * θ)) : ∃ P ≠ (0 : MvPolynomial (Option σ) k),
    P.totalDegree ≤ card σ * ((c * s + c) * s) + s * (card σ * (c * s) + 1) ∧ aeval (Option.elim · θ z) P = 0 := by
  have := f.fin
  have := char_zero_extension k K
  obtain ⟨r, ψ, poly_f, e, h3, h4⟩ := prime_ideal_divisibility_sequence h1 phi_is_nonzero
  have ha := (h3.mono (Nat.mul_le_mul_left c hs)).mul h2
  rw [← mul_assoc, ← e] at ha
  have i := IsIntegral.of_finite (adjoin k (range z)) (algebraMap _ K r * θ)
  have dl := (minpoly.natDegree_le (A := adjoin k (range z)) (algebraMap _ K r * θ)).trans hs
  obtain ⟨R, d1, e1⟩ := binomial_poly_def lifted_char_poly_eval monomial_weight f r (h4.mono (Nat.mul_le_mul_left c hs))
  choose Q d2 e2 using fun n => binomial_poly_def lifted_char_poly_eval monomial_weight f (c := (c * s + c) * s) _ fun O o => (basis_enum ha O o n).trans ((pow_mul _ _ _).symm.trans_le
    (pow_le_pow_right₀ (height_one_le_derivation_approximation_framework z O) (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans dl))))
  have m := minpoly.ne_zero i
  have v := minpoly.aeval (adjoin k (range z)) (algebraMap _ K r * θ)
  generalize minpoly (adjoin k (range z)) (algebraMap _ K r * θ) = χ at dl e2 m v
  have ev : ∀ t : K, aeval (Option.elim · t z) (∑ n ∈ Finset.range (χ.natDegree + 1), rename some (Q n) * (rename some R * X none) ^ n) = Polynomial.aeval (algebraMap _ K r * t) χ := fun t => by
    rw [Polynomial.aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, map_mul, aeval_rename, aeval_rename, aeval_X, Algebra.smul_def, ← e2, ← e1]
    rfl
  refine ⟨_, fun q => Polynomial.map_ne_zero (f := algebraMap _ K) m (Polynomial.funext fun t => ?_), totalDegree_finsetSum_le fun n l => ?_, (ev θ).trans v⟩
  · have := ev ((algebraMap _ K r)⁻¹ * t)
    rwa [q, map_zero, mul_inv_cancel_left₀ ((_root_.map_ne_zero _).2 poly_f), eq_comm, ← Polynomial.eval_map_algebraMap, ← Polynomial.eval_zero (x := t)] at this
  · exact (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (d2 n)) ((totalDegree_pow _ _).trans (Nat.mul_le_mul ((Nat.le_of_lt_succ (Finset.mem_range.1 l)).trans dl)
      ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans d1) (totalDegree_X _).le)))))
omit lifted_char_poly_eval monomial_weight f
def tower_height_base (s : ℕ) : ℕ := s * (((s + 1) * s + (s + 1)) * s) + s * (s * ((s + 1) * s) + 1)
def constant_map_preserves_degree_bound (N B m a : ℕ) : ℕ := (N * (B * N * a + (N * (B * (B + B)) * B + 1) * m + B * B) + N * (B * (B + B))) * B + (B + 1) * B
theorem tuple_x (s : ℕ) : (s + 2) ^ constant_map_preserves_degree_bound (s + 1) (tower_height_base s) s s ≤ iterated_ack 6 (100 ^ 1) s := by
  have a : bounded_by_m 6 10 s (s + 1) := .step_succ .le_of_le_R
  have b : bounded_by_m 6 10 s (tower_height_base s) := .add (.mul .le_of_le_R (.mul (.add (.mul (.step_succ .le_of_le_R) .le_of_le_R) (.step_succ .le_of_le_R)) .le_of_le_R)) (.mul .le_of_le_R (.step_succ (.mul .le_of_le_R (.mul (.step_succ .le_of_le_R) .le_of_le_R))))
  generalize tower_height_base s = B at b
  have t : bounded_by_m 6 20 s ((s + 1) * (B * (B + B))) := .mul a.mono (.mul b.mono (.add b.mono b.mono))
  exact bounded_by_m.mono (j := 40) (.pow (.step_succ .le_of_le_R) (.add (.mul (.add (.mul a.mono (.add (.add (.mul (.mul b.mono a.mono) .le_of_le_R) (.mul (.step_succ (.mul t.mono b.mono)) .le_of_le_R)) (.mul b.mono b.mono))) t.mono) b.mono)
    (.mul (.step_succ b.mono) b.mono)))
theorem polynomial_eval_difference_bound (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (monomial_weight : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) : transcendence_main_conjectures.V.bounded_rank_division_property := by
  refine ⟨_, tuple_x, ?_⟩
  rintro s k K _ _ _ _ - σ _ _ z D f ⟨hn, -, hs, θ, top, φ, phi_is_nonzero, hφ⟩ m hm
  classical
  obtain ⟨ξ, h_lift_sequence⟩ : ∃ ξ : Fin (card (Option σ)) → K, range ξ = insert θ (range z) := ⟨transcendence_main_conjectures.V.over_of_apply (Option.elim · θ z), ((Fintype.equivFin _).symm.surjective.range_comp _).trans (Option.range_eq _)⟩
  have hN : card (Option σ) ≤ s + 1 := Fintype.card_option.trans_le (Nat.succ_le_succ hn)
  have p1 : ∀ n, ∀ a ∈ span k (insert 1 (range ξ)) ^ n, H k z ((s + 1) * n) (φ ^ n * a) := fun n a q O o => by
    rw [map_mul, map_pow, pow_mul]
    refine (mul_le_mul' le_rfl (valuation_bound_transcendence_basis_replacement.valuation_span_power_height_bound o q)).trans ((mul_pow _ _ _).symm.trans_le (pow_le_pow_left' ?_ n))
    refine (mul_le_mul' le_rfl (ht_monotone_in_diameter (γ := ht ![θ] O * ht z O) (one_le_mul (height_one_le_derivation_approximation_framework _ _) (height_one_le_derivation_approximation_framework _ _)) fun i => ?_)).trans ((mul_assoc _ _ _).symm.trans_le ((mul_le_mul' (hφ O o) le_rfl).trans_eq (pow_succ _ _).symm))
    rcases h_lift_sequence.le ⟨i, rfl⟩ with e | ⟨j, e⟩
    exacts [e ▸ (valuation_le_height ![θ] O 0).trans (le_mul_of_one_le_right' (height_one_le_derivation_approximation_framework _ _)), e ▸ (valuation_le_height z O j).trans (le_mul_of_one_le_left' (height_one_le_derivation_approximation_framework _ _))]
  have p2 : ∀ a ∈ span k (insert 1 (range ξ)), H k z (s + 1) (φ * a) := fun a q => by simpa only [pow_one, mul_one] using p1 1 a ((pow_one (span k (insert 1 (range ξ)))).ge q)
  obtain ⟨d, d0, hd⟩ := valuation_bound_transcendence_basis_replacement.auxiliary_denominator_existence lifted_char_poly_eval monomial_weight f eta (B := tower_height_base s) (m := m) (a := s) rfl rfl ξ (h_lift_sequence ▸ subset_insert _ _) (h_lift_sequence ▸ top) fun a q =>
    (rel lifted_char_poly_eval monomial_weight f hs phi_is_nonzero (by simpa only [mul_one] using p2 1 (Submodule.subset_span (.inl rfl))) (p2 a (Submodule.span_mono (subset_insert _ _) q))).imp fun P h => ⟨h.1, h.2.1.trans (by unfold tower_height_base; gcongr), h.2.2⟩
  replace hd : ∀ g, full_diophantine_data D m (fun O => ht z O ^ s) g → d * g ∈ span k (insert 1 (range ξ)) ^ constant_map_preserves_degree_bound (card (Option σ)) (tower_height_base s) m s := fun g q =>
    hd g fun O o => (q O o).mono (pow_le_pow_left' (height_monotone_in_family (h_lift_sequence ▸ subset_insert _ _)) s)
  have lc : constant_map_preserves_degree_bound (card (Option σ)) (tower_height_base s) m s ≤ constant_map_preserves_degree_bound (s + 1) (tower_height_base s) s s := by
    unfold constant_map_preserves_degree_bound
    gcongr
  generalize constant_map_preserves_degree_bound (card (Option σ)) (tower_height_base s) m s = c at hd lc
  generalize constant_map_preserves_degree_bound (s + 1) (tower_height_base s) s s = c' at lc
  refine ⟨?_, fun g g' q q' => ?_⟩
  · have e : span k (insert 1 (range ξ)) ^ c = span k ((insert 1 (Finset.univ.image ξ) ^ c : Finset K) : Set K) := by simp [Submodule.span_pow]
    have : Module.Finite k (span k (insert 1 (range ξ)) ^ c :) := e ▸ inferInstance
    refine (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.mulLeft k d).restrict (p := cubic_rational_function_identity D m) fun g q => hd g fun O o => (pred_intersection_iff.1 q O o).mono (one_le_pow₀ (height_one_le_derivation_approximation_framework _ _)))
      fun a b h => Subtype.ext (mul_left_cancel₀ d0 (congrArg Subtype.val h))).trans (e ▸ (finrank_span_finset_le_card _).trans (Finset.card_pow_le.trans ?_))
    exact (Nat.pow_le_pow_left ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans ((Finset.card_fin _).trans_le hN)))) c).trans (Nat.pow_le_pow_right (by omega) lc)
  by_cases degree_bound_s : g' = 0
  · exact ⟨1, one_ne_zero, fun O _ => by
      rw [map_one, one_mul]
      exact ht_monotone_in_diameter (one_le_pow₀ (height_one_le_derivation_approximation_framework _ _)) fun i => by simp [degree_bound_s]⟩
  have l : (s + 1) * c ≤ (s + 2) ^ c' := (Nat.mul_le_mul (Nat.le_succ _) lc).trans (Nat.mul_le_pow (by omega) _)
  refine ⟨φ ^ c * (d * g'), mul_ne_zero (pow_ne_zero _ phi_is_nonzero) (mul_ne_zero d0 degree_bound_s), fun O o => ?_⟩
  obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := height_attained ![g / g'] O <;> rw [← e, ← map_mul]
  · exact (mul_one (φ ^ c * (d * g'))).symm ▸ (p1 c _ (hd g' q')).mono l O o
  · rw [Matrix.cons_val_fin_one, mul_assoc, mul_assoc, mul_div_cancel₀ _ degree_bound_s]
    exact (p1 c _ (hd g q)).mono l O o
end transcendence_main_conjectures.delta_integrality_discriminant.V
