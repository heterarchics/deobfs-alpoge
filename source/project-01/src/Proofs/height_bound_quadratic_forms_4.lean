import Proofs.theta_matrix_quadratic_forms
import Proofs.schmidt_subspace_bound
import Proofs.homogeneous_vanishing_transfer
import Proofs.homogeneous_poly_construction

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K schmidt_evertse_ferretti_toolkit elimination_height_bounds MvPolynomial NumberField Height Module Function Set

def base_count_bound (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def power_two_le_n (k g N : ℕ) : ℕ := (base_count_bound k g N + 1) * k + 2

def size (k g N : ℕ) : ℕ := base_count_bound k g N + power_two_le_n k g N * N ^ (2 * g) + power_two_le_n k g N + k + 1

def intermediate_bound (e : ℕ → ℕ) (k g N : ℕ) : ℕ := bound e (size k g N) + power_two_le_n k g N * N ^ (2 * g) * k + k

theorem card_eq_ncard_of_weighted_sum (g N : ℕ) : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) = N ^ (2 * g) := by
  simp [two_mul, pow_add]

section
variable {ι B L : Type} [DecidableEq B] [Field L]

theorem preserved_under_ring_map_matrix_quadratic_forms (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L} (h : weighted_homogeneous_schmidt_evertse_ferretti_toolkit β Q) : weighted_homogeneous_schmidt_evertse_ferretti_toolkit β (map i Q) :=
  let _ := i.toAlgebra
  h.map i

theorem eval_zero_iff_under_scaling [Fintype B] (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L} (h : weighted_homogeneous_schmidt_evertse_ferretti_toolkit β Q) {κ : B → ℂ}
    (hκ : ∀ b, κ b ≠ 0) (x : ι → L) : eval (fun l => κ (β l) * i (x l)) (map i Q) = 0 ↔ eval x Q = 0 := by
  rw [(preserved_under_ring_map_matrix_quadratic_forms i h).eval_scaled_polynomial_vanishes hκ]
  exact .trans (by rw [map_eval]; rfl) (_root_.map_eq_zero i)

theorem residue_pair_def.eval_zero_iff_homogeneous {i : L →+* ℂ} {x : ι → L} {p : ι → ℂ} (h : residue_pair_def i x p)
    {Q : MvPolynomial ι L} {n : ℕ} (hQ : Q.IsHomogeneous n) : eval p (map i Q) = 0 ↔ eval x Q = 0 := by
  obtain ⟨κ, hκ, rfl⟩ := h
  exact eval_zero_iff_under_scaling i (degree_bound_trivial_iff_homogeneous.2 ⟨n, hQ⟩) (κ := fun _ => κ) (fun _ => hκ) x

end

variable {g N M c d k r : ℕ} {L : Type} [Field L] [NumberField L] {z : theta_data_structure g M L}
  {f : Option (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N} {ρ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → (Fin d → Option (Option (Fin g))) → L}

theorem weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2.ideal_generator_map (h : weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2) {Ω : Matrix (Fin g) (Fin g) ℂ} (sym_implies : symmetric_positive_definite_imaginary Ω) (hN : Even N) (hM : M ≠ 0)
    (hk : N * k.factorial ∣ M) {J : Type} (s : Finset J) (H : J → MvPolynomial (Fin r × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) ℂ)
    (hs : ∑ j ∈ s, (H j).totalDegree ≤ k) (hH : ∀ j ∈ s, weighted_homogeneous_schmidt_evertse_ferretti_toolkit Prod.fst (H j) ∧
      ∃ a : Fin r → V (Fin g), eval (fun v => evaluation_2 N Ω (a v.1) v.2) (H j) ≠ 0) :
    ∃ l : Fin r → _, ∀ j ∈ s, eval (fun v => evaluation_2 N Ω (main_result_degree_four M (l v.1)) v.2) (H j) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := h g N M k r Ω (s.image H) sym_implies hN hM hk
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans hs) (Finset.forall_mem_image.2 hH)
  exact ⟨l, fun j hj => hl _ (Finset.mem_image_of_mem H hj)⟩

variable (z f ρ) in
def solution_set_matrix_quadratic_forms : Set (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L) :=
  {x | ∃ l, residue_pair_def z.i x (evaluation_2 N z.Ω (main_result_degree_four M l)) ∧ logHeight x ≤ logHeight z.y ∧
    ∀ b ∉ range f, eval x (pderiv b (expand_via_dual f b (ρ b))) ≠ 0}

theorem solution_set_cardinality_bound_matrix_quadratic_forms (hT : height_bounded_proportional_point) (hD : weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2) (hN : Even N) (hM : M ≠ 0) {a : ℕ}
    (hk : N * k.factorial ∣ M) (ha : a + r * N ^ (2 * g) * d ≤ k)
    (hf : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (evaluation_2 N z.Ω a ∘ f) Q = 0) → Q = 0)
    (hρ : ∀ b ∉ range f, ∃ a, eval (evaluation_2 N z.Ω a) (pderiv b (map z.i (expand_via_dual f b (ρ b)))) ≠ 0) :
    schmidt_evertse_ferretti_toolkit.strong_nondegeneracy r a f (solution_set_matrix_quadratic_forms z f ρ) := by
  classical
  intro S hS h
  have hom (b) : (pderiv b (expand_via_dual f b (ρ b))).IsHomogeneous (d - 1) := (is_homogeneous_of_construction b (ρ b)).pderiv
  have d₁ (H : MvPolynomial (Fin r × Option (Fin g)) L) :
      (rename (Prod.map id f) (map z.i H)).totalDegree ≤ H.totalDegree :=
    (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))
  have d₂ (v : Fin r × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) :
      (rename (Prod.mk v.1) (map z.i (pderiv v.2 (expand_via_dual f v.2 (ρ v.2))))).totalDegree ≤ d :=
    (totalDegree_rename_le _ _).trans (((hom v.2).map z.i).totalDegree_le.trans (Nat.sub_le _ _))
  obtain ⟨l, hl⟩ := hD.ideal_generator_map z.symm_implies hN hM hk
    (S.disjSum (Finset.univ.filter fun v : Fin r × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N => v.2 ∉ range f))
    (Sum.elim (fun H => rename (Prod.map id f) (map z.i H))
      fun v => rename (Prod.mk v.1) (map z.i (pderiv v.2 (expand_via_dual f v.2 (ρ v.2))))) (by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine (add_le_add ((Finset.sum_le_sum fun H _ => d₁ H).trans hS)
        ((Finset.sum_le_card_nsmul _ _ d fun v _ => d₂ v).trans (Nat.mul_le_mul_right d ?_))).trans ha
      exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_prod, card_eq_ncard_of_weighted_sum, Fintype.card_fin])) (by
      rintro (H | v) m
      · obtain ⟨h0, hb⟩ := h H (Finset.inl_mem_disjSum.1 m)
        obtain ⟨a, ha⟩ := (preserved_under_ring_map_matrix_quadratic_forms z.i hb).exists_eval_ne_zero_charZero (p := fun a => evaluation_2 N z.Ω a ∘ f) hf
          ((map_ne_zero_iff _ (map_injective z.i z.i.injective)).2 h0)
        exact ⟨(preserved_under_ring_map_matrix_quadratic_forms z.i hb).rename (φ := Prod.map id f) (β' := Prod.fst) id fun _ => rfl, a,
          by rwa [Sum.elim_inl, eval_rename]⟩
      · obtain ⟨a, ha⟩ := hρ v.2 (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 m)).2
        refine ⟨(degree_bound_trivial_iff_homogeneous.2 ⟨_, (hom v.2).map z.i⟩).rename (φ := Prod.mk v.1) (β' := Prod.fst) (fun _ => v.1)
          fun _ => rfl, fun _ => a, ?_⟩
        rwa [Sum.elim_inr, eval_rename, ← pderiv_map])
  choose x hx hh using fun j => hT g N M L z hM ((dvd_mul_right _ _).trans hk) (l j)
  refine ⟨x, fun j => ⟨l j, hx j, hh j, fun b hb => mt ((hx j).eval_zero_iff_homogeneous (hom b)).2 ?_⟩, fun H m => ?_⟩
  · have := hl (.inr (j, b)) (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩))
    rwa [Sum.elim_inr, eval_rename] at this
  · have := hl (.inl H) (Finset.inl_mem_disjSum.2 m)
    choose κ hκ e using hx
    rw [Sum.elim_inl, eval_rename] at this
    refine mt (eval_zero_iff_under_scaling z.i (h H m).2 hκ _).2 fun o => this ?_
    rw [← o]
    exact congrArg (MvPolynomial.eval · (map z.i H)) (funext fun v => congrFun (e v.1) (f v.2))

theorem height_lower_bound_for_solutions (hK : homogeneous_derivative_vanishing) (hI : theta_determinant_nonvanishing g N) (hH : height_comparison_bound_matrix_quadratic_forms_2 g N M c)
    (hρ : ∀ b ∉ range f, ∀ a, eval (evaluation_2 N z.Ω a) (map z.i (expand_via_dual f b (ρ b))) = 0)
    {x : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L} (hx : x ∈ solution_set_matrix_quadratic_forms z f ρ) :
    finite_dg_structure f (fun b => expand_via_dual f b (ρ b)) x ∧ logHeight x ≤ logHeight z.y ∧
      ∀ v, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f (fun b => expand_via_dual f b (ρ b)) x v →
        (g + 2) * logHeight z.y - c * finrank ℚ L ≤ logHeight (tangent_determinant v) := by
  obtain ⟨l, hl, hh, hs⟩ := hx
  have h (b) (hb : b ∉ range f) : eval x (expand_via_dual f b (ρ b)) = 0 ∧ eval x (pderiv b (expand_via_dual f b (ρ b))) ≠ 0 :=
    ⟨(hl.eval_zero_iff_homogeneous (is_homogeneous_of_construction b (ρ b))).1 (hρ b hb _), hs b hb⟩
  refine ⟨vandermonde_nonvanishing h, hh, fun v ratio_le_sum_cross => sub_le_iff_le_add.2 (hH L z l _ ?_)⟩
  obtain ⟨κ, hκ, e⟩ := hl
  have := determinant_scaling_identity_schmidt_evertse_ferretti_toolkit z.i hκ h ratio_le_sum_cross (extend_derivations_to_adjoin N z.Ω (main_result_degree_four M l)) fun b hb j => by
    rw [← e, ← ring_hom_map_construction]
    exact hK g N d z.Ω _ z.symm_implies ((is_homogeneous_of_construction b (ρ b)).map z.i) (hρ b hb) _ j
  exact ⟨_, fun o => hI z.Ω z.symm_implies (main_result_degree_four M l) (this.trans (by rw [o, zero_smul])), this⟩

theorem divisibility_bound_with_sum {e : ℕ → ℕ} {k C : ℕ → ℕ → ℕ} (hC : determinant_height_bound_statement e C) (hK : homogeneous_derivative_vanishing)
    (hT : height_bounded_proportional_point) (hD : weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2) (hE : spec_map_vanishing k) (h2 : Even N) (hI : theta_determinant_nonvanishing g N)
    (hM : M ≠ 0) (hd : N * (intermediate_bound e (k g N) g N).factorial ∣ M) (hH : height_comparison_bound_matrix_quadratic_forms_2 g N M c) :
    height_bound_property_matrix_quadratic_forms_2 g M fun d => bound e (size (k g N) g N) * (c + 1) * d +
      ∑ n ∈ Finset.range (bound e (size (k g N) g N)), C n d := by
  intro L _ _ z
  obtain ⟨f, d, ρ, hk, hf, hz, hρ⟩ := hE g N M L z h2 hI hM
    ((Nat.mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hd)
  generalize k g N = k at hd hk hz ⊢
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (hf _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have morphism_evaluation_at_points : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ base_count_bound k g N := by
    rw [Fintype.card_prod, card_eq_ncard_of_weighted_sum, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have h := schmidt_subspace_bound_at_limit (n := size k g N) (r := power_two_le_n k g N) (R := computable_pred_degree_bounded d f)
    (z := fun s : _ × _ => ρ s.1 s.2) hC inj (by rw [card_eq_ncard_of_weighted_sum, size]; omega) (by rw [size]; omega)
    (fun b _ => is_left_of_degree_bound (by rw [size]; omega) b) (logHeight_nonneg z.y)
    (fun x hx => by
      simp only [eval_map_eq_apply]
      exact height_lower_bound_for_solutions hK hI hH (fun b hb => by rw [ring_hom_map_construction]; exact (hρ b hb).1) hx)
    (solution_set_cardinality_bound_matrix_quadratic_forms hT hD h2 hM hd (by
      have := Nat.mul_le_mul_left (power_two_le_n k g N * N ^ (2 * g)) hk
      rw [intermediate_bound]
      omega) hf fun b hb => by rw [ring_hom_map_construction]; exact (hρ b hb).2)
  have hr : (power_two_le_n k g N : ℝ) ≤ bound e (size k g N) :=
    Nat.cast_le.2 (le_trans (by rw [size]; omega) (bound_le_self e _))
  have hc : (power_two_le_n k g N : ℝ) = (base_count_bound k g N + 1) * k + 2 := by rw [power_two_le_n]; push_cast; rfl
  have h1 : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L))
  have h3 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 morphism_evaluation_at_points) 1) hz (logHeight_nonneg _) (by positivity)
  have h4 : (power_two_le_n k g N : ℝ) * (c + 1) * finrank ℚ L ≤
      bound e (size k g N) * (c + 1) * finrank ℚ L * (1 + Real.log |(discr L : ℝ)|) :=
    le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (by linarith))
  rw [Fintype.card_option, Fintype.card_fin] at h
  rw [Nat.cast_add, add_mul]
  push_cast at h h4 ⊢
  rw [hc] at h h4
  have : (0 : ℝ) ≤ finrank ℚ L := by positivity
  linarith

theorem computability_of_pair_functions {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) :
    (Computable fun p : ℕ × ℕ => power_two_le_n (k p.1 p.2) p.1 p.2) ∧
      Computable fun p : ℕ × ℕ => size (k p.1 p.2) p.1 p.2 := by
  have hk : Computable fun p : ℕ × ℕ => k p.1 p.2 := hk
  have h₁ : Computable fun p : ℕ × ℕ => base_count_bound (k p.1 p.2) p.1 p.2 := by
    unfold base_count_bound
    fun_prop
  have h₂ : Computable fun p : ℕ × ℕ => power_two_le_n (k p.1 p.2) p.1 p.2 :=
    number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (number_field_discriminant_height_bounds.prime_ideal_containment_set.add h₁ (.const 1)) hk) (.const 2)
  exact ⟨h₂, number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.add h₁ (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul h₂ (by fun_prop))) h₂) hk) (.const 1)⟩

theorem reduce_to_single_pivot : dual_extension_main_theorem := by
  intro e k
  refine ⟨fun g N => (intermediate_bound e (k g N) g N).factorial - 1, fun g N => bound e (size (k g N) g N),
    fun he hk => ?_, fun C hC hK hT hD hE g N c hN h2 hI hH => ?_⟩
  · obtain ⟨h₁, h₂⟩ := computability_of_pair_functions hk
    have h₃ := (bound_computable he).comp h₂
    have h₄ : Computable fun p : ℕ × ℕ => intermediate_bound e (k p.1 p.2) p.1 p.2 :=
      number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.add h₃ (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul h₁ (by fun_prop)) hk)) hk
    exact ⟨number_field_discriminant_height_bounds.prime_ideal_containment_set.sub_2 (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_factorial_computable_function_closure_5 h₄) (.const 1), h₃⟩
  · exact divisibility_bound_with_sum hC hK hT hD hE h2 hI (mul_ne_zero hN (Nat.succ_ne_zero _))
      (by rw [Nat.sub_add_cancel (Nat.factorial_pos _)]) hH

end matrix_quadratic_forms_2
