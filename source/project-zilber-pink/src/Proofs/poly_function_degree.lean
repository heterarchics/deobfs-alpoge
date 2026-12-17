import Proofs.relation_power_laws
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)

def hermitian_complex_structure {d : Type} (n : ℕ) (φ : (d → ℂ) → ℂ) : Prop :=
  ∃ G : MvPolynomial d ℂ, G.totalDegree ≤ n ∧ ∀ o, φ o = eval o G
section
variable {d : Type} {m n : ℕ} {φ ψ : (d → ℂ) → ℂ}
theorem hermitian_complex_structure.mono (h : hermitian_complex_structure m φ) (hmn : m ≤ n) : hermitian_complex_structure n φ := let ⟨G, h1, h2⟩ := h; ⟨G, h1.trans hmn, h2⟩
theorem hermitian_complex_structure.const (c : ℂ) : hermitian_complex_structure n (fun _ : d → ℂ => c) := ⟨.C c, by simp, by simp⟩
theorem hermitian_complex_structure.submodule_finite_support_basis (j : d) : hermitian_complex_structure 1 (fun o : d → ℂ => o j) := ⟨.X j, by simp, by simp⟩
theorem hermitian_complex_structure.add (h : hermitian_complex_structure n φ) (h' : hermitian_complex_structure n ψ) : hermitian_complex_structure n fun o => φ o + ψ o :=
  let ⟨G, h1, h2⟩ := h; let ⟨G', h3, h4⟩ := h'
  ⟨G + G', (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun o => by simp [h2, h4]⟩
theorem hermitian_complex_structure.mul (h : hermitian_complex_structure m φ) (h' : hermitian_complex_structure n ψ) : hermitian_complex_structure (m + n) fun o => φ o * ψ o :=
  let ⟨G, h1, h2⟩ := h; let ⟨G', h3, h4⟩ := h'
  ⟨G * G', (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun o => by simp [h2, h4]⟩
theorem hermitian_complex_structure.smul (c : ℂ) (h : hermitian_complex_structure n φ) : hermitian_complex_structure n fun o => c * φ o := by
  simpa using (hermitian_complex_structure.const (n := 0) c).mul h
theorem hermitian_complex_structure.congr (h : hermitian_complex_structure n φ) (e : ∀ o, ψ o = φ o) : hermitian_complex_structure n ψ := by rwa [funext e]
theorem hermitian_complex_structure.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (s : Finset ι) {f : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, hermitian_complex_structure n (f i)) :
    hermitian_complex_structure n fun o => ∑ i ∈ s, f i o := by
  induction s using Finset.cons_induction with
  | empty => simpa using hermitian_complex_structure.const 0
  | cons a s ha ih =>
    simpa only [Finset.sum_cons] using
      (h a (Finset.mem_cons_self _ _)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
theorem hermitian_complex_structure.height_prod_le {ι : Type} (s : Finset ι) {f : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, hermitian_complex_structure n (f i)) :
    hermitian_complex_structure (s.card * n) fun o => ∏ i ∈ s, f i o := by
  induction s using Finset.cons_induction with
  | empty => simpa using hermitian_complex_structure.const 1
  | cons a s ha ih =>
    simpa only [Finset.prod_cons, Finset.card_cons, Nat.succ_mul, add_comm] using
      (h a (Finset.mem_cons_self _ _)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
end

theorem mv_poly_coeff_number_theoretic_transfer {d : Type} (h : MvPolynomial d ℂ) (b : d → ℂ) : ∀ i, hermitian_complex_structure i fun o => (affine_substitution_poly h b o).coeff i := by
  induction h using MvPolynomial.induction_on with
  | C a => exact fun i => (hermitian_complex_structure.const ((Polynomial.C a).coeff i)).congr fun o => by simp [affine_substitution_poly]
  | add p q hp hq => exact fun i => ((hp i).add (hq i)).congr fun o => by simp [affine_substitution_poly]
  | mul_X p j hp =>
    have e : ∀ o, affine_substitution_poly (p * .X j) b o =
        Polynomial.C (b j) * affine_substitution_poly p b o + Polynomial.C (o j) * (affine_substitution_poly p b o * Polynomial.X) := fun o => by
      simp only [affine_substitution_poly, map_mul, MvPolynomial.aeval_X]; ring
    rintro (_ | i)
    · exact ((hp 0).smul (b j)).congr fun o => by simp [e]
    · refine (((hp (i + 1)).smul (b j)).add ((hp i).mul (hermitian_complex_structure.submodule_finite_support_basis j))).congr fun o => ?_
      rw [e, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, mul_comm (o j)]

def power_sum_inverse (s : Multiset ℂ) (k : ℕ) : ℂ := (s.map fun t => t⁻¹ ^ k).sum

theorem hensel_unique_root (s : Multiset ℂ) (hs : ∀ t ∈ s, t ≠ 0) :
    (((s.map fun t => Polynomial.X - Polynomial.C t).prod : Polynomial ℂ) : PowerSeries ℂ) *
      PowerSeries.mk (fun j => power_sum_inverse s (j + 1)) =
    -((Polynomial.derivative (s.map fun t => Polynomial.X - Polynomial.C t).prod : Polynomial ℂ) : PowerSeries ℂ) := by
  induction s using Multiset.induction_on with
  | empty => ext j; simp [power_sum_inverse]
  | cons a s ih =>
    have a0 : a ≠ 0 := hs a (Multiset.mem_cons_self _ _)
    have e1 : PowerSeries.mk (fun j => power_sum_inverse (a ::ₘ s) (j + 1)) =
        PowerSeries.mk (fun j => a⁻¹ ^ (j + 1)) + PowerSeries.mk (fun j => power_sum_inverse s (j + 1)) := by
      ext j; simp [power_sum_inverse]
    have e2 : (PowerSeries.X - PowerSeries.C a) * PowerSeries.mk (fun j => a⁻¹ ^ (j + 1)) = -1 := by
      ext j
      rcases j with _ | j
      · simp [sub_mul, a0]
      · rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j), pow_succ' a⁻¹ (j + 1),
          mul_inv_cancel_left₀ a0, sub_self, neg_zero]
    have ih' := ih fun t ht => hs t (Multiset.mem_cons_of_mem ht)
    rw [e1, Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul]
    generalize (s.map fun t => Polynomial.X - Polynomial.C t).prod = G at ih' ⊢
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C,
      map_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    linear_combination (G : PowerSeries ℂ) * e2 + (PowerSeries.X - PowerSeries.C a) * ih'

theorem coeff_antidiagonal_identity (f : Polynomial ℂ) (hf : f.coeff 0 ≠ 0) (k : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f.coeff p.1 * power_sum_inverse f.roots (p.2 + 1) = -(f.coeff (k + 1) * (k + 1)) := by
  have h1 := hensel_unique_root f.roots fun t ht e => hf (by
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact Polynomial.isRoot_of_mem_roots (e ▸ ht))
  have h2 := (IsAlgClosed.splits f).eq_prod_roots
  have h3 : (f : PowerSeries ℂ) * PowerSeries.mk (fun j => power_sum_inverse f.roots (j + 1)) =
      -((Polynomial.derivative f : Polynomial ℂ) : PowerSeries ℂ) := by
    generalize (f.roots.map fun t => Polynomial.X - Polynomial.C t).prod = G at h1 h2
    generalize PowerSeries.mk (fun j => power_sum_inverse f.roots (j + 1)) = Q at h1 ⊢
    generalize f.leadingCoeff = a at h2
    rw [h2, Polynomial.derivative_C_mul, Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc, h1, mul_neg]
  have h4 := congrArg (PowerSeries.coeff k) h3
  simpa [PowerSeries.coeff_mul, Polynomial.coeff_derivative] using h4

theorem mv_poly_roots {d : Type} {h : MvPolynomial d ℂ} {b : d → ℂ} (hb : eval b h ≠ 0) (k : ℕ) :
    hermitian_complex_structure (k + 1) fun o => power_sum_inverse (affine_substitution_poly h b o).roots (k + 1) := by
  have c0 : ∀ o, (affine_substitution_poly h b o).coeff 0 = eval b h := fun o => by
    rw [Polynomial.coeff_zero_eq_eval_zero, affine_substitution_eval, zero_smul, add_zero]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hk : (0, k) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
    refine ((((mv_poly_coeff_number_theoretic_transfer h b (k + 1)).smul (k + 1)).add (hermitian_complex_structure.height_sum_le_bounded_arithmetic_instances_3 ((Finset.HasAntidiagonal.antidiagonal k).erase (0, k))
      (f := fun p o => (affine_substitution_poly h b o).coeff p.1 * power_sum_inverse (affine_substitution_poly h b o).roots (p.2 + 1)) fun p hp => ?_)).smul
      (-(eval b h)⁻¹)).congr fun o => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h2
      have h3 : p.2 < k := by
        by_contra hc
        exact h1 (Prod.ext (by simp only; omega) (by simp only; omega))
      exact ((mv_poly_coeff_number_theoretic_transfer h b p.1).mul (ih p.2 h3)).mono (by omega)
    · have := coeff_antidiagonal_identity (affine_substitution_poly h b o) (by rwa [c0]) k
      rw [← Finset.add_sum_erase _ _ hk, c0] at this
      field_simp
      linear_combination this

def hankel_matrix (s : Multiset ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := of fun i j => power_sum_inverse s (i + j + 1)

theorem hankel_matrix_factorization (s : Multiset ℂ) (n : ℕ) {ι : Type} [Fintype ι] (e : ι ≃ s.toFinset) : hankel_matrix s n =
    (of fun (i : Fin n) (t : ι) => (e t).1⁻¹ ^ (i : ℕ) * (s.count (e t).1 * (e t).1⁻¹)) *
      of fun (t : ι) (j : Fin n) => (e t).1⁻¹ ^ (j : ℕ) := by
  ext i j
  simp only [hankel_matrix, power_sum_inverse, of_apply, mul_apply, Finset.sum_multiset_map_count]
  rw [← Finset.sum_coe_sort, ← e.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [nsmul_eq_mul]; ring

theorem hankel_det_bound (s : Multiset ℂ) (n : ℕ) (h : (hankel_matrix s n).det ≠ 0) : n ≤ s.toFinset.card := by
  have h1 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit h))
  rw [hankel_matrix_factorization s n (Equiv.refl _)] at h1
  have h2 := h1.symm.le.trans ((rank_mul_le_right _ _).trans (rank_le_card_height _))
  rwa [Fintype.card_fin, Fintype.card_coe] at h2

theorem hankel_det_nonzero (s : Multiset ℂ) (hs : ∀ t ∈ s, t ≠ 0) : (hankel_matrix s s.toFinset.card).det ≠ 0 := by
  let e := s.toFinset.equivFin.symm
  have boolean_component_weight : (vandermonde fun t => (e t).1⁻¹).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.2 fun t t' h => e.injective (Subtype.ext (inv_injective h))
  rw [hankel_matrix_factorization s _ e, det_mul]
  refine mul_ne_zero ?_ boolean_component_weight
  have : (of fun (i t : Fin s.toFinset.card) => (e t).1⁻¹ ^ (i : ℕ) * (s.count (e t).1 * (e t).1⁻¹)) =
      (vandermonde fun t => (e t).1⁻¹)ᵀ * diagonal fun t => (s.count (e t).1 * (e t).1⁻¹ : ℂ) := by
    ext i t; simp [mul_diagonal, vandermonde]
  rw [this, det_mul, det_transpose, det_diagonal]
  refine mul_ne_zero boolean_component_weight (Finset.prod_ne_zero_iff.2 fun t _ => ?_)
  have hm := Multiset.mem_toFinset.1 (e t).2
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Multiset.count_ne_zero.2 hm)) (inv_ne_zero (hs _ hm))

theorem discriminant_bound_property_holds_number_theoretic_transfer : extension_existence_property := by
  intro d _ h b hb
  have hcard : ∀ o, (weight_ker_subgroup h b o).ncard = (affine_substitution_poly h b o).roots.toFinset.card := fun o => by
    rw [roots_eq_finset_roots hb, Set.ncard_coe_finset]
  have hle : ∀ o, (weight_ker_subgroup h b o).ncard ≤ h.totalDegree := fun o => by
    rw [hcard]
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    have := MvPolynomial.aeval_natDegree_le (n := 1) h le_rfl
      (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (o i)) fun i => by compute_degree
    rwa [mul_one] at this
  refine ⟨fun o => ⟨roots_finite hb o, hle o⟩, ?_⟩
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : BddAbove (Set.range fun o => (weight_ker_subgroup h b o).ncard) := ⟨_, by rintro _ ⟨o, rfl⟩; exact hle o⟩
  obtain ⟨orthogonal_pair_l, h_basic_proj⟩ := Nat.sSup_mem (Set.range_nonempty _) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hmax : ∀ o, (weight_ker_subgroup h b o).ncard ≤ (weight_ker_subgroup h b orthogonal_pair_l).ncard := fun o =>
    (le_csSup homogeneous_poly_eval_bound_galois_valuation_analytic_structure ⟨o, rfl⟩).trans (le_of_eq h_basic_proj.symm)
  have hn := hle orthogonal_pair_l
  rw [hcard orthogonal_pair_l] at hmax hn
  have kernel_nonzero := hankel_det_nonzero (affine_substitution_poly h b orthogonal_pair_l).roots fun t ht e => hb (by
    have := Polynomial.isRoot_of_mem_roots ht
    rwa [Polynomial.IsRoot, affine_substitution_eval, e, zero_smul, add_zero] at this)
  generalize (affine_substitution_poly h b orthogonal_pair_l).roots.toFinset.card = n at hmax hn kernel_nonzero
  have hp : hermitian_complex_structure (n * (2 * n)) fun o => (hankel_matrix (affine_substitution_poly h b o).roots n).det := by
    refine (hermitian_complex_structure.height_sum_le_bounded_arithmetic_instances_3 Finset.univ (f := fun (σ : Equiv.Perm (Fin n)) o =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, hankel_matrix (affine_substitution_poly h b o).roots n (σ i) i) fun σ _ => hermitian_complex_structure.smul _ ?_).congr
      fun o => det_apply' _
    have := hermitian_complex_structure.height_prod_le (n := 2 * n) Finset.univ (f := fun i o => hankel_matrix (affine_substitution_poly h b o).roots n (σ i) i) fun i _ =>
      (mv_poly_roots hb (σ i + i)).mono (by have := (σ i).2; have := i.2; omega)
    simpa using this
  obtain ⟨D, h1, h2⟩ := hp
  refine ⟨D, ?_, h1.trans (by nlinarith), fun o ho o' => ?_⟩
  · rintro rfl
    exact kernel_nonzero (by simpa using h2 orthogonal_pair_l)
  · rw [hcard o]
    exact (hmax o').trans (hankel_det_bound _ _ (by rwa [← h2 o] at ho))

end matrix_quadratic_form_bounds.number_theoretic_transfer
