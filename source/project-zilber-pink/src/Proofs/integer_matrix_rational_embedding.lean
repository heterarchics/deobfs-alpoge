import Mathlib
import Proofs.bounded_monic_evaluation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.main_hypotheses_bundle_automorphic_transfer_framework_2
open Matrix

section h_section_63
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem dot_product_bound_valuation_ring_properties_2 {κ : Type} [Fintype κ] (a b : κ → ℤ) (B : ℕ) (ha : ∀ k, |a k| ≤ B)
    (hb : ∀ k, |b k| ≤ B) : |∑ k, a k * b k| ≤ ((Fintype.card κ * B * B : ℕ) : ℤ) := by
  calc |∑ k, a k * b k| ≤ ∑ k, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, ((B : ℤ) * B) := by
        apply Finset.sum_le_sum; intro k _; rw [abs_mul]
        exact mul_le_mul (ha k) (hb k) (abs_nonneg _) (by positivity)
    _ = ((Fintype.card κ * B * B : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring

def flatten_matrix_family (v : ι → Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n × Fin n) ι ℤ := fun of_symm_c i => v i of_symm_c.1 of_symm_c.2

def matrix_to_pair_function (T : Matrix (Fin n) (Fin n) ℤ) : Fin n × Fin n → ℤ := fun of_symm_c => T of_symm_c.1 of_symm_c.2

theorem matrix_vec_mul_commutes_with_cast_valuation_ring_properties_2 {α β : Type} [Fintype β] (M : Matrix α β ℤ) (w : β → ℤ) :
    M.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (w i : ℚ)) = fun i => ((M *ᵥ w) i : ℚ) := by
  funext i
  simp [mulVec, dotProduct]

theorem bounded_integer_coefficient_decomposition_valuation_ring_properties_2 (v : ι → Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (boolean_component_weight : ∀ i p q, |v i p q| ≤ B) (hT : ∀ p q, |T p q| ≤ B)
    (hli : LinearIndependent ℚ fun i => (v i).map (Int.cast : ℤ → ℚ))
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun i => (v i).map (Int.cast : ℤ → ℚ))) :
    ∃ (d : ℤ) (N : ι → ℤ), d ≠ 0 ∧
      |d| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) ∧
      (∀ i, |N i| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ)) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ i, ((N i : ℚ) / d) • (v i).map (Int.cast : ℤ → ℚ) := by
  classical
  set A : Matrix (Fin n × Fin n) ι ℤ := flatten_matrix_family v with hA
  set G : Matrix ι ι ℤ := Aᵀ * A with hG
  set y : ι → ℤ := Aᵀ *ᵥ matrix_to_pair_function T with hy
  set trivial_at_other_places : Matrix (Fin n × Fin n) ι ℚ := A.map (Int.cast : ℤ → ℚ) with h_a_le_bound
  set quotient_Galois_by_subgroup : Matrix ι ι ℚ := G.map (Int.cast : ℤ → ℚ) with h_g_bound
  have h_ga_le_as : quotient_Galois_by_subgroup = trivial_at_other_placesᵀ * trivial_at_other_places := by
    rw [h_g_bound, hG, h_a_le_bound]
    ext i j
    simp [Matrix.mul_apply]
  obtain ⟨x₀, hx₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  have h_trivial_eval : trivial_at_other_places *ᵥ x₀ = fun of_symm_c => (matrix_to_pair_function T of_symm_c : ℚ) := by
    funext of_symm_c
    have := congrFun (congrFun hx₀ of_symm_c.1) of_symm_c.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
    rw [show ((matrix_to_pair_function T of_symm_c : ℤ) : ℚ) = ((T of_symm_c.1 of_symm_c.2 : ℤ) : ℚ) from rfl, ← this]
    simp [h_a_le_bound, hA, flatten_matrix_family, mulVec, dotProduct, mul_comm]
  have h_alg_map_injective : ∀ x : ι → ℚ, trivial_at_other_places *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h0 : ∑ i, x i • (v i).map (Int.cast : ℤ → ℚ) = 0 := by
      ext p q
      have := congrFun hx (p, q)
      simpa [h_a_le_bound, hA, flatten_matrix_family, mulVec, dotProduct, Matrix.sum_apply, mul_comm] using this
    funext i
    exact (Fintype.linearIndependent_iff.1 hli) x h0 i
  have fderiv_injective_2 : ∀ x : ι → ℚ, quotient_Galois_by_subgroup *ᵥ x = 0 → x = 0 := by
    intro x hx
    apply h_alg_map_injective
    have h1 : x ⬝ᵥ (quotient_Galois_by_subgroup *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [h_ga_le_as, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h1
    exact dotProduct_self_eq_zero.1 h1
  have h_q_in_omega_set : quotient_Galois_by_subgroup.det = ((G.det : ℤ) : ℚ) := by
    rw [h_g_bound]
    exact (RingHom.map_det (Int.castRingHom ℚ) G).symm
  have hd : G.det ≠ 0 := by
    intro h0
    have : quotient_Galois_by_subgroup.det = 0 := by rw [h_q_in_omega_set, h0, Int.cast_zero]
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 this
    exact hx0 (fderiv_injective_2 x hx)
  have approx_comap_prop : ∀ i j, |G i j| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i j
    have h := dot_product_bound_valuation_ring_properties_2 (fun of_symm_c : Fin n × Fin n => A of_symm_c i) (fun of_symm_c => A of_symm_c j) B
      (fun of_symm_c => boolean_component_weight i of_symm_c.1 of_symm_c.2) (fun of_symm_c => boolean_component_weight j of_symm_c.1 of_symm_c.2)
    have e : G i j = ∑ of_symm_c : Fin n × Fin n, A of_symm_c i * A of_symm_c j := by simp [hG, Matrix.mul_apply]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have hyb : ∀ i, |y i| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i
    have h := dot_product_bound_valuation_ring_properties_2 (fun of_symm_c : Fin n × Fin n => A of_symm_c i) (fun of_symm_c => matrix_to_pair_function T of_symm_c) B
      (fun of_symm_c => boolean_component_weight i of_symm_c.1 of_symm_c.2) (fun of_symm_c => hT of_symm_c.1 of_symm_c.2)
    have e : y i = ∑ of_symm_c : Fin n × Fin n, A of_symm_c i * matrix_to_pair_function T of_symm_c := by simp [hy, mulVec, dotProduct]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have differentiability_of_matrix_determinant : ∀ M : Matrix ι ι ℤ, (∀ i j, |M i j| ≤ ((n * n * B * B : ℕ) : ℤ)) →
      |M.det| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) := by
    intro M hM
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hM
    simp only [AbsoluteValue.abs_apply, nsmul_eq_mul] at h
    refine h.trans (le_of_eq ?_); push_cast; ring
  have h_quotient_vmap : quotient_Galois_by_subgroup *ᵥ x₀ = fun i => (y i : ℚ) := by
    rw [h_ga_le_as, ← mulVec_mulVec, h_trivial_eval, hy, ← matrix_vec_mul_commutes_with_cast_valuation_ring_properties_2, h_a_le_bound, Matrix.transpose_map]
  have h_basis_ext : quotient_Galois_by_subgroup *ᵥ (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • fun i => (y i : ℚ) := by
    rw [h_g_bound, matrix_vec_mul_commutes_with_cast_valuation_ring_properties_2, mulVec_cramer]
    funext i; simp
  have h_solution_exists : (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • x₀ := by
    have h : quotient_Galois_by_subgroup *ᵥ ((fun i => (cramer G y i : ℚ)) - (G.det : ℚ) • x₀) = 0 := by
      rw [mulVec_sub, mulVec_smul, h_basis_ext, h_quotient_vmap, sub_self]
    exact sub_eq_zero.1 (fderiv_injective_2 _ h)
  have hd' : (G.det : ℚ) ≠ 0 := by exact_mod_cast hd
  have hx : ∀ i, x₀ i = (cramer G y i : ℚ) / G.det := by
    intro i
    have h := congrFun h_solution_exists i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [eq_div_iff hd', h]; ring
  refine ⟨G.det, cramer G y, hd, differentiability_of_matrix_determinant G approx_comap_prop, ?_, ?_⟩
  · intro i
    rw [cramer_apply]
    apply differentiability_of_matrix_determinant
    intro a b
    rw [updateCol_apply]
    split_ifs
    · exact hyb a
    · exact approx_comap_prop a b
  · rw [← hx₀]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]

end h_section_63

section evaluation_continuity_factorization
variable {n : ℕ}

def gl_to_rational_matrix (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := γ.1.map (Int.cast : ℤ → ℚ)

theorem gl_to_rational_matrix_mul (a b : GL (Fin n) ℤ) : gl_to_rational_matrix (a * b) = gl_to_rational_matrix a * gl_to_rational_matrix b := by
  ext i j
  simp [gl_to_rational_matrix, Units.val_mul, Matrix.mul_apply]

theorem gl_to_rational_matrix_one : gl_to_rational_matrix (1 : GL (Fin n) ℤ) = 1 := by
  simp [gl_to_rational_matrix]

theorem gl_to_rational_matrix_injective : Function.Injective (gl_to_rational_matrix (n := n)) := by
  intro a b h
  apply Units.ext
  ext i j
  have := congrFun (congrFun h i) j
  simpa [gl_to_rational_matrix] using this

def products_bounded_length (germ_at_zero : Set (GL (Fin n) ℤ)) (k : ℕ) : Set (GL (Fin n) ℤ) :=
  {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ germ_at_zero) ∧ l.length ≤ k ∧ l.prod = γ}

def span_of_bounded_products (germ_at_zero : Set (GL (Fin n) ℤ)) (k : ℕ) : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) :=
  Submodule.span ℚ (gl_to_rational_matrix '' products_bounded_length germ_at_zero k)

variable (germ_at_zero : Set (GL (Fin n) ℤ))

theorem products_bounded_length_monotone {k k' : ℕ} (h : k ≤ k') : products_bounded_length germ_at_zero k ⊆ products_bounded_length germ_at_zero k' := by
  rintro γ ⟨l, hl, hlen, rfl⟩
  exact ⟨l, hl, hlen.trans h, rfl⟩

theorem span_of_bounded_products_monotone : Monotone (span_of_bounded_products germ_at_zero) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (products_bounded_length_monotone germ_at_zero h))

theorem span_shifted_by_group_element {g : GL (Fin n) ℤ} (hg : g ∈ germ_at_zero) (k : ℕ) :
    span_of_bounded_products germ_at_zero k ≤ (span_of_bounded_products germ_at_zero (k + 1)).comap (LinearMap.mulLeft ℚ (gl_to_rational_matrix g)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  show gl_to_rational_matrix g * gl_to_rational_matrix l.prod ∈ span_of_bounded_products germ_at_zero (k + 1)
  rw [← gl_to_rational_matrix_mul]
  refine Submodule.subset_span ⟨g * l.prod, ⟨g :: l, ?_, by simpa using hlen, by simp⟩, rfl⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hg
  · exact hl x hx

theorem span_stabilization_step (k : ℕ) (h : span_of_bounded_products germ_at_zero (k + 1) ≤ span_of_bounded_products germ_at_zero k) : span_of_bounded_products germ_at_zero (k + 2) ≤ span_of_bounded_products germ_at_zero (k + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  cases l with
  | nil => exact Submodule.subset_span ⟨1, ⟨[], by simp, by simp, rfl⟩, rfl⟩
  | cons g l' =>
    have hg : g ∈ germ_at_zero := hl g (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l', x ∈ germ_at_zero := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hlen' : l'.length ≤ k + 1 := by simpa using hlen
    have hm : gl_to_rational_matrix l'.prod ∈ span_of_bounded_products germ_at_zero k := h (Submodule.subset_span ⟨l'.prod, ⟨l', hl', hlen', rfl⟩, rfl⟩)
    have := span_shifted_by_group_element germ_at_zero hg k hm
    simpa [List.prod_cons, gl_to_rational_matrix_mul] using this

theorem span_stabilization_persists (j : ℕ) (h : span_of_bounded_products germ_at_zero (j + 1) ≤ span_of_bounded_products germ_at_zero j) : ∀ m, j ≤ m → span_of_bounded_products germ_at_zero m ≤ span_of_bounded_products germ_at_zero j := by
  have hs : ∀ m, j ≤ m → span_of_bounded_products germ_at_zero (m + 1) ≤ span_of_bounded_products germ_at_zero m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact span_stabilization_step germ_at_zero m ih
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (hs m hm).trans ih

theorem span_stabilizes_within_n_squared : ∃ j ≤ n * n, span_of_bounded_products germ_at_zero (j + 1) ≤ span_of_bounded_products germ_at_zero j := by
  by_contra hc
  push_neg at hc
  have key : ∀ j, j ≤ n * n + 1 → j ≤ Module.finrank ℚ (span_of_bounded_products germ_at_zero j) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hlt : span_of_bounded_products germ_at_zero j < span_of_bounded_products germ_at_zero (j + 1) :=
        lt_of_le_not_ge (span_of_bounded_products_monotone germ_at_zero (Nat.le_succ j)) (hc j (by omega))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have h1 := key (n * n + 1) le_rfl
  have h2 : Module.finrank ℚ (span_of_bounded_products germ_at_zero (n * n + 1)) ≤ n * n := by
    have := Submodule.finrank_le (span_of_bounded_products germ_at_zero (n * n + 1))
    simpa [Module.finrank_matrix] using this
  omega

theorem bound_at_square_dimension (m : ℕ) : span_of_bounded_products germ_at_zero m ≤ span_of_bounded_products germ_at_zero (n * n) := by
  obtain ⟨j, hj, h⟩ := span_stabilizes_within_n_squared germ_at_zero
  rcases le_total m (n * n) with hm | hm
  · exact span_of_bounded_products_monotone germ_at_zero hm
  · exact (span_stabilization_persists germ_at_zero j h m (hj.trans hm)).trans (span_of_bounded_products_monotone germ_at_zero hj)

def subgroup_generated_by_set (hs : ∀ g ∈ germ_at_zero, g⁻¹ ∈ germ_at_zero) : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ germ_at_zero) ∧ l.prod = γ}
  mul_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
    refine ⟨l ++ l', ?_, by simp⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl x hx
    · exact hl' x hx
  one_mem' := ⟨[], by simp, rfl⟩
  inv_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map (·⁻¹)).reverse, ?_, by simp [List.prod_inv_reverse]⟩
    intro x hx
    simp only [List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hs y (hl y hy)

theorem span_of_closure_bounded (hs : ∀ g ∈ germ_at_zero, g⁻¹ ∈ germ_at_zero) :
    Submodule.span ℚ (gl_to_rational_matrix '' (Subgroup.closure germ_at_zero : Set (GL (Fin n) ℤ))) ≤ span_of_bounded_products germ_at_zero (n * n) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hc : Subgroup.closure germ_at_zero ≤ subgroup_generated_by_set germ_at_zero hs :=
    (Subgroup.closure_le _).2 fun g hg => ⟨[g], by simpa using hg, by simp⟩
  obtain ⟨l, hl, rfl⟩ := hc hγ
  exact bound_at_square_dimension germ_at_zero l.length (Submodule.subset_span ⟨l.prod, ⟨l, hl, le_rfl, rfl⟩, rfl⟩)

theorem product_entry_bound_valuation_ring_properties_2 (b : ℕ) (l : List (GL (Fin n) ℤ)) (hl : ∀ g ∈ l, ∀ i j, |g.1 i j| ≤ b) :
    ∀ i j, |l.prod.1 i j| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := by
  induction l with
  | nil =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | cons g l ih =>
    intro i j
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hg := hl g (List.mem_cons_self ..)
    rw [List.prod_cons, Units.val_mul, Matrix.mul_apply]
    calc |∑ r, g.1 i r * l.prod.1 r j| ≤ ∑ r, |g.1 i r * l.prod.1 r j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin n, ((b : ℤ) * (((n * b + 1) ^ l.length : ℕ) : ℤ)) := by
          apply Finset.sum_le_sum; intro r _; rw [abs_mul]
          exact mul_le_mul (hg i r) (ih' r j) (abs_nonneg _) (by positivity)
      _ ≤ (((n * b + 1) ^ (g :: l).length : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, List.length_cons, pow_succ]
          push_cast
          have : (0 : ℤ) ≤ ((n : ℤ) * b + 1) ^ l.length := by positivity
          nlinarith

end evaluation_continuity_factorization

section Core
variable {n : ℕ}

theorem rational_combination_with_bounded_coefficients (germ_at_zero : Set (GL (Fin n) ℤ)) (hs : ∀ g ∈ germ_at_zero, g⁻¹ ∈ germ_at_zero) (b : ℕ)
    (hb : ∀ g ∈ germ_at_zero, ∀ i j, |g.1 i j| ≤ b) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (hT : ∀ i j, |T i j| ≤ B) (hB : (n * b + 1) ^ (n * n) ≤ B)
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (gl_to_rational_matrix '' (Subgroup.closure germ_at_zero : Set (GL (Fin n) ℤ)))) :
    ∃ (s : Finset (GL (Fin n) ℤ)) (c : GL (Fin n) ℤ → ℚ), (∀ γ ∈ s, γ ∈ products_bounded_length germ_at_zero (n * n) ∧
      ∃ d N : ℤ, d ≠ 0 ∧ |d| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧
        |N| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧ c γ = (N : ℚ) / d) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ γ ∈ s, c γ • gl_to_rational_matrix γ := by
  classical
  have hW : T.map (Int.cast : ℤ → ℚ) ∈ span_of_bounded_products germ_at_zero (n * n) := span_of_closure_bounded germ_at_zero hs hmem
  obtain ⟨bs, hbs, h_deformation, hli⟩ := exists_linearIndependent ℚ (gl_to_rational_matrix '' products_bounded_length germ_at_zero (n * n))
  haveI : Finite bs := hli.finite
  letI : Fintype bs := Fintype.ofFinite bs
  have hch : ∀ m : bs, ∃ γ, γ ∈ products_bounded_length germ_at_zero (n * n) ∧ gl_to_rational_matrix γ = m.1 := fun m => hbs m.2
  choose e he1 e2_intertwining using hch
  have e_injective_2 : Function.Injective e := by
    intro m m' h
    apply Subtype.ext
    rw [← e2_intertwining m, ← e2_intertwining m', h]
  set v : bs → Matrix (Fin n) (Fin n) ℤ := fun m => (e m).1 with boolean_component_weight
  have h_val_pos : (fun m => (v m).map (Int.cast : ℤ → ℚ)) = ((↑) : bs → Matrix (Fin n) (Fin n) ℚ) := by
    funext m; exact e2_intertwining m
  have h_weighted_monomial : LinearIndependent ℚ fun m => (v m).map (Int.cast : ℤ → ℚ) := by rw [h_val_pos]; exact hli
  have h_val_nonzero_in_set : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun m => (v m).map (Int.cast : ℤ → ℚ)) := by
    rw [h_val_pos, Subtype.range_coe, h_deformation]; exact hW
  have hvb : ∀ m p q, |v m p q| ≤ B := by
    intro m p q
    obtain ⟨l, hl, hlen, hle⟩ := he1 m
    have h1 := product_entry_bound_valuation_ring_properties_2 b l (fun g hg => hb g (hl g hg)) p q
    rw [hle] at h1
    have h2 : (n * b + 1) ^ l.length ≤ (n * b + 1) ^ (n * n) := Nat.pow_le_pow_right (by omega) hlen
    calc |v m p q| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := h1
      _ ≤ (B : ℤ) := by exact_mod_cast h2.trans hB
  obtain ⟨d, N, hd, hdb, h_sc_reaches, hrep⟩ := bounded_integer_coefficient_decomposition_valuation_ring_properties_2 v T B hvb hT h_weighted_monomial h_val_nonzero_in_set
  have hk : Fintype.card bs ≤ n * n := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hH : (Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs ≤
      (n * n).factorial * (n * n * B * B + 1) ^ (n * n) := by
    apply Nat.mul_le_mul (Nat.factorial_le hk)
    calc (n * n * B * B) ^ Fintype.card bs ≤ (n * n * B * B + 1) ^ Fintype.card bs :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (n * n * B * B + 1) ^ (n * n) := Nat.pow_le_pow_right (Nat.succ_pos _) hk
  have h_apply_11 : (((Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs : ℕ) : ℤ) ≤
      (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) := by exact_mod_cast hH
  let c : GL (Fin n) ℤ → ℚ := fun γ => if h : ∃ m, e m = γ then (N h.choose : ℚ) / d else 0
  have hce : ∀ m, c (e m) = (N m : ℚ) / d := by
    intro m
    have h : ∃ m', e m' = e m := ⟨m, rfl⟩
    simp only [c, dif_pos h]
    rw [e_injective_2 h.choose_spec]
  refine ⟨Finset.univ.image e, c, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hγ
    exact ⟨he1 m, d, N m, hd, hdb.trans h_apply_11, (h_sc_reaches m).trans h_apply_11, hce m⟩
  · rw [Finset.sum_image fun x _ y _ h => e_injective_2 h, hrep]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hce m, show (v m).map (Int.cast : ℤ → ℚ) = gl_to_rational_matrix (e m) from rfl]

end Core

section Num

theorem two_pow_le_ackermann3 (z : ℕ) : 2 ^ z ≤ ack 3 z := by
  rw [ack_three]
  have h1 : 2 ^ (z + 3) = 8 * 2 ^ z := by ring
  have h2 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  omega

theorem polynomial_le_two_pow_valuation_ring_properties_2 (x : ℕ) (hx : 10 ≤ x) : 3 * (x * x + 1) + 2 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [pow_succ]
    nlinarith

theorem tower_bound_le_triple_ackermann (x : ℕ) (hx : 10 ≤ x) :
    (x * x).factorial * (x * x * ((x * x + 1) ^ (x * x)) * ((x * x + 1) ^ (x * x)) + 1) ^ (x * x) ≤
      ack 3 (ack 3 (ack 3 x)) := by
  set y := x * x + 1 with hy
  set B := y ^ (x * x) with hB
  have hy1 : 1 ≤ y := by omega
  have hxy : x * x ≤ y := by omega
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ hy1
  have eval_ne_zero_2 : B ≤ y ^ y := Nat.pow_le_pow_right hy1 hxy
  have h1 : x * x * B * B + 1 ≤ y ^ (2 * y + 1) := by
    have : x * x * B * B + 1 ≤ y * B * B := by
      have : 1 ≤ B * B := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    calc x * x * B * B + 1 ≤ y * B * B := this
      _ ≤ y * y ^ y * y ^ y := by gcongr
      _ = y ^ (2 * y + 1) := by ring
  have h2 : (x * x * B * B + 1) ^ (x * x) ≤ y ^ ((2 * y + 1) * y) := by
    calc (x * x * B * B + 1) ^ (x * x) ≤ (y ^ (2 * y + 1)) ^ (x * x) := Nat.pow_le_pow_left h1 _
      _ ≤ (y ^ (2 * y + 1)) ^ y := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hy1) hxy
      _ = y ^ ((2 * y + 1) * y) := by rw [← pow_mul]
  have h3 : (x * x).factorial ≤ y ^ y :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left hxy _).trans (Nat.pow_le_pow_right hy1 hxy))
  have h4 : (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ y ^ (y + (2 * y + 1) * y) := by
    rw [pow_add]; exact Nat.mul_le_mul h3 h2
  have h5 : y ^ (y + (2 * y + 1) * y) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have reduction_coordinate_height_dichotomy : y * (y + (2 * y + 1) * y) ≤ 2 ^ (3 * y + 2) := by
    have h_eval_pair : y ≤ 2 ^ y := (Nat.lt_two_pow_self).le
    have : y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := by nlinarith
    calc y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := this
      _ ≤ 4 * (2 ^ y * 2 ^ y * 2 ^ y) := by gcongr
      _ = 2 ^ (3 * y + 2) := by ring
  have h7 : 3 * y + 2 ≤ 2 ^ x := polynomial_le_two_pow_valuation_ring_properties_2 x hx
  calc (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := h4.trans h5
    _ ≤ 2 ^ (2 ^ (2 ^ x)) := Nat.pow_le_pow_right (by norm_num)
        (reduction_coordinate_height_dichotomy.trans (Nat.pow_le_pow_right (by norm_num) h7))
    _ ≤ ack 3 (ack 3 (ack 3 x)) := by
        refine (two_pow_le_ackermann3 _).trans (ack_mono_right 3 ?_)
        refine (Nat.pow_le_pow_right (by norm_num) (two_pow_le_ackermann3 x)).trans ?_
        exact two_pow_le_ackermann3 _

end Num

section Final

theorem rational_with_bounded_denominator_is_representable (K : ℕ) (d N : ℤ) (hd : d ≠ 0) (h_log_le_linear : |d| ≤ K) (noetherian_factorization : |N| ≤ K) (hK : 1 ≤ K) :
    vanishing_ideal_cone_geometry K ((N : ℚ) / d) := by
  refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C N, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun P => Polynomial.coeff P 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
    simp at h1
    exact hd h1
  · have : (Polynomial.C d * Polynomial.X - Polynomial.C N).natDegree ≤ 1 := by compute_degree
    omega
  · intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs with h1 h0
    · exact absurd (h1.symm.trans h0) (by norm_num)
    · simpa using h_log_le_linear
    · simpa using noetherian_factorization
    · simp
  · have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    field_simp
    simp

theorem triple_ackermann_le_fast_growing (x : ℕ) : ack 3 (ack 3 (ack 3 x)) ≤ A 9 x := by
  have fiber_product_construction : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  have hm : Monotone (ack 6) := ack_mono_right 6
  have h3 : ack 3 (ack 3 (ack 3 x)) ≤ (ack 6)^[3] x := by
    show ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 6 (ack 6 x))
    calc ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 3 (ack 3 x)) := ack_mono_left _ (by norm_num)
      _ ≤ ack 6 (ack 6 (ack 3 x)) := hm (ack_mono_left _ (by norm_num))
      _ ≤ ack 6 (ack 6 (ack 6 x)) := hm (hm (ack_mono_left _ (by norm_num)))
  have e : (ack 6)^[9] x = (ack 6)^[3] ((ack 6)^[6] x) := by rw [← Function.iterate_add_apply]
  unfold A; rw [e]
  exact h3.trans (hm.iterate 3 (Function.id_le_iterate_of_id_le fiber_product_construction 6 x))

theorem function_dominates_identity_valuation_ring_properties_2 {F : ℕ → ℕ} (g : fast_growing_structure F) (y : ℕ) : y ≤ F y := by
  have fiber_product_construction : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  exact (Function.id_le_iterate_of_id_le fiber_product_construction 9 y).trans (g.le y)

theorem double_iteration_le_iterated_bound {F : ℕ → ℕ} (g : fast_growing_structure F) (R : ℕ) : F (F R) ≤ iterate_99 F R := by
  have fiber_product_construction : id ≤ F := fun y => function_dominates_identity_valuation_ring_properties_2 g y
  have e : F^[99] R = F^[97] (F^[2] R) := by rw [← Function.iterate_add_apply]
  unfold iterate_99; rw [e]
  exact Function.id_le_iterate_of_id_le fiber_product_construction 97 _

theorem reduction_preserves_predicate_valuation_ring_properties_2 (F G : ℕ → ℕ) (g : fast_growing_structure F) (hG : ∀ R, iterate_99 F R ≤ G R) (red : self_referential_property F)
    (exists_witness_bounded_search_witness : almost_complex_lattice_automorphic.derivations_valuations_frobenius.ad_image_span_condition) : ad_image_span_condition G := by
  intro D M R hSd h_fderiv_dot hTi i
  obtain ⟨h_growth_conditions_2, h_6, hy⟩ := hSd
  obtain ⟨hn, hc⟩ := h_6
  have gen := (red D R ⟨h_growth_conditions_2, ⟨hn, hc⟩, hy⟩).2.2 M h_fderiv_dot.1 h_fderiv_dot.2.2
  have h_config_exists : R ≤ F R := function_dominates_identity_valuation_ring_properties_2 g R
  have height_bounds_5 : 10 ≤ F R := by unfold growth_param_conditions at h_growth_conditions_2; omega
  have hnx : D.n ≤ F R := hn.trans h_config_exists
  let germ_at_zero : Set (almost_complex_lattice_automorphic.gl_int D.n) := {γ | γ ∈ D.tag_of M ∧ pure_shimura_bounds_composite_structure (F R) γ}
  have hs : ∀ g ∈ germ_at_zero, g⁻¹ ∈ germ_at_zero := fun g hg =>
    ⟨inv_mem hg.1, fun a b => ⟨(hg.2 a b).2, by simpa using (hg.2 a b).1⟩⟩
  have hb : ∀ g ∈ germ_at_zero, ∀ a b, |g.1 a b| ≤ F R := fun g hg a b => (hg.2 a b).1
  have hT' : almost_complex_lattice_automorphic.ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
    first
    | simp [almost_complex_lattice_automorphic.ad, Pi.single_apply]
    | (unfold almost_complex_lattice_automorphic.ad; simp [Pi.single_apply])
  have hmem : (D.L.c i).map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (gl_to_rational_matrix '' (Subgroup.closure germ_at_zero : Set (almost_complex_lattice_automorphic.gl_int D.n))) := by
    rw [← hT']
    refine Submodule.span_mono ?_ (exists_witness_bounded_search_witness D M h_fderiv_dot.1 h_fderiv_dot.2.1 hTi (Pi.single i 1))
    first
    | exact Set.image_mono fun γ hγ => gen.1 hγ
    | (rintro _ ⟨γ, hγ, rfl⟩; exact ⟨γ, gen.1 hγ, rfl⟩)
  have hxx : F R ≤ F R * F R + 1 := by nlinarith
  have h_aeval_simp : F R * F R + 1 ≤ (F R * F R + 1) ^ (F R * F R) :=
    Nat.le_self_pow (by positivity) _
  have h_t_upper : ∀ p q, |D.L.c i p q| ≤ (((F R * F R + 1) ^ (F R * F R) : ℕ) : ℤ) := by
    intro p q
    have h1 : R ≤ (F R * F R + 1) ^ (F R * F R) := h_config_exists.trans (hxx.trans h_aeval_simp)
    exact (hc i p q).trans (by exact_mod_cast h1)
  have h_extra_bound_2 : (D.n * F R + 1) ^ (D.n * D.n) ≤ (F R * F R + 1) ^ (F R * F R) := by
    have h1 : D.n * F R + 1 ≤ F R * F R + 1 := by have := Nat.mul_le_mul_right (F R) hnx; omega
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
  obtain ⟨s, c, eval2_homogeneous_scaling_compatible_embedding_lifting, heq⟩ := rational_combination_with_bounded_coefficients germ_at_zero hs (F R) hb (D.L.c i) _ h_t_upper h_extra_bound_2 hmem
  set bounded_strip_region := (F R * F R + 1) ^ (F R * F R) with h_polarization_compat
  have hH : (D.n * D.n).factorial * (D.n * D.n * bounded_strip_region * bounded_strip_region + 1) ^ (D.n * D.n) ≤ G R := by
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    have h3 : D.n * D.n * bounded_strip_region * bounded_strip_region + 1 ≤ F R * F R * bounded_strip_region * bounded_strip_region + 1 := by
      have := Nat.mul_le_mul_right bounded_strip_region (Nat.mul_le_mul_right bounded_strip_region h2); omega
    calc (D.n * D.n).factorial * (D.n * D.n * bounded_strip_region * bounded_strip_region + 1) ^ (D.n * D.n)
        ≤ (F R * F R).factorial * (F R * F R * bounded_strip_region * bounded_strip_region + 1) ^ (F R * F R) :=
          Nat.mul_le_mul (Nat.factorial_le h2)
            ((Nat.pow_le_pow_left h3 _).trans (Nat.pow_le_pow_right (by omega) h2))
      _ ≤ ack 3 (ack 3 (ack 3 (F R))) := tower_bound_le_triple_ackermann (F R) height_bounds_5
      _ ≤ A 9 (F R) := triple_ackermann_le_fast_growing (F R)
      _ ≤ F (F R) := g.le (F R)
      _ ≤ iterate_99 F R := double_iteration_le_iterated_bound g R
      _ ≤ G R := hG R
  have one_le_h : 1 ≤ (D.n * D.n).factorial * (D.n * D.n * bounded_strip_region * bounded_strip_region + 1) ^ (D.n * D.n) :=
    Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.succ_pos _) _)
  refine ⟨s, c, fun γ hγ => ?_, ?_⟩
  · obtain ⟨⟨l, hl, _, rfl⟩, d, N, hd, hdb, h_sc_reaches, h_coeff_vanishes_2⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting γ hγ
    refine ⟨(D.tag_of M).list_prod_mem fun g hg => (hl g hg).1, ?_⟩
    rw [h_coeff_vanishes_2]
    have h_coeff_degree_3 : ((((D.n * D.n).factorial * (D.n * D.n * bounded_strip_region * bounded_strip_region + 1) ^ (D.n * D.n) : ℕ) : ℤ)) ≤ (G R : ℤ) := by
      exact_mod_cast hH
    exact rational_with_bounded_denominator_is_representable (G R) d N hd (hdb.trans h_coeff_degree_3) (h_sc_reaches.trans h_coeff_degree_3) (one_le_h.trans hH)
  · rw [hT', heq]
    rfl

theorem iterated_bound_satisfies_predicate (F : ℕ → ℕ) (g : fast_growing_structure F) (red : self_referential_property F) (exists_witness_bounded_search_witness : almost_complex_lattice_automorphic.derivations_valuations_frobenius.ad_image_span_condition) : ad_image_span_condition (iterate_99 F) :=
  reduction_preserves_predicate_valuation_ring_properties_2 F (iterate_99 F) g (fun _ => le_rfl) red exists_witness_bounded_search_witness

end Final

end fast_growing_bounds_algebraic.M.main_hypotheses_bundle_automorphic_transfer_framework_2
