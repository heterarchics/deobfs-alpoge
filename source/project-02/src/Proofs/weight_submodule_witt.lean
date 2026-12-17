import Proofs.witt_vector_cross_product

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace flat_filtration_submodules

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def graded_lex_index (l : ι) : tree_node_tree_pullback_submodule (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

theorem embed_index_pair_injective : Function.Injective (graded_lex_index : ι → tree_node_tree_pullback_submodule (fun _ : ι => 2)) := fun l l' h => by
  simpa [graded_lex_index] using congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : ι => 2) => v.1.1) h

theorem ring_hom_ext_on_variables_shear_substitution_decomposition {R : Type} [CommRing R] {f g : MvPolynomial ι ℤ →+* R} (h : ∀ l, f (X l) = g (X l)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun c => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) c) h

theorem mem_ball_mono {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem one_in_filtered_module_at_zero {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h'
    exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
  subst ha0
  simpa [degree_2] using h

theorem product_in_valuation_ring_witt_valuation_ring_filtration {σ : Type} (S : Finset σ) {ω : ι → ℝ} (f : σ → combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) (c : σ → ℝ)
    (h : ∀ s ∈ S, f s ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (c s)) : ∏ s ∈ S, f s ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (∑ s ∈ S, c s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_in_filtered_module_at_zero (p := p) (ω := ω) le_rfl
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h s (Finset.mem_insert_self s S)) (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

theorem symbol_coeff_zero_eq_rename_map (g : MvPolynomial ι ℤ) :
    (symbol p 2 g).coeff 0 = rename graded_lex_index (map (Int.castRingHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) g) := by
  have h : (WittVector.constantCoeff (p := p) (R := combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι)).comp
      (eval₂Hom (Int.castRingHom _) (teichm_ller_lift p (fun _ : ι => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
      (rename graded_lex_index : MvPolynomial ι (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι).toRingHom.comp (map (Int.castRingHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :=
    ring_hom_ext_on_variables_shear_substitution_decomposition fun l => by simp [teichm_ller_lift, graded_lex_index, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h g
  simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    WittVector.constantCoeff_apply] at this
  exact this

theorem symbol_coeff_zero_pow_p_equals_witt (g : MvPolynomial ι ℤ) : (symbol p 2 g).coeff 0 ^ p = def_witt_coeff_power p 2 g := by
  have : CharP (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) p
  have h : (frobenius (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) p).comp
      ((rename graded_lex_index : MvPolynomial ι (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι).toRingHom.comp (map (Int.castRingHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))) =
      (map_stab p (fun _ : ι => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).toRingHom.comp (map (Int.castRingHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :=
    ring_hom_ext_on_variables_shear_substitution_decomposition fun l => by simp [map_stab, teichm_ller_lift, graded_lex_index, frobenius_def]
  rw [symbol_coeff_zero_eq_rename_map]
  simpa [frobenius_def, def_witt_coeff_power] using RingHom.congr_fun h g

theorem valuation_of_mapped_finsupp_formula (ω : ι → ℝ) (d : ι →₀ ℕ) :
    degree_2 p ω (Finsupp.mapDomain graded_lex_index d) = (d.sum fun l n => (n : ℝ) * ω l) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [degree_2, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  simp only [monomial_weight, graded_lex_index, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

theorem symbol_coeff_zero_in_weight_submodule (ω : ι → ℝ) (g : MvPolynomial ι ℤ) (c : ℝ)
    (h : ∀ d ∈ g.support, (d.sum fun l n => (n : ℝ) * ω l) ≤ c) :
    (symbol p 2 g).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (c / p) := by
  classical
  rw [symbol_coeff_zero_eq_rename_map]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [support_rename_of_injective embed_index_pair_injective] at ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
  rw [valuation_of_mapped_finsupp_formula]
  exact div_le_div_of_nonneg_right (h d (support_map_subset _ _ hd)) (Nat.cast_nonneg p)

theorem symbol_coeff_zero_in_val_filtered (g : MvPolynomial ι ℤ) (hg : g.totalDegree ≤ 2) :
    (symbol p 2 g).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 / p) := by
  refine symbol_coeff_zero_in_weight_submodule 1 g 2 fun d hd => ?_
  have h := (le_totalDegree hd).trans hg
  have : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h
  simpa [Finsupp.sum] using this

theorem symbol_coeff_zero_weighted_homogeneous_bound (w : ι → ℕ) (g : MvPolynomial ι ℤ) (m : ℕ)
    (hg : g.IsWeightedHomogeneous w m) :
    (symbol p 2 g).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (w l : ℝ)) (m / p) := by
  refine symbol_coeff_zero_in_weight_submodule _ g m fun d hd => le_of_eq ?_
  have h := hg (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h
  rw [← h]
  simp [Finsupp.sum]


section has_rational_expansion
variable (p) {σ 𝒲 κ : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ)
  (D : ℕ) (E : ℝ) (V : 𝒲 → ℝ)

def filtration_submodule_flat_filtration_submodules (t : ℕ) : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ t * (p * D)) (_ : ∀ v, (t : ℝ) * (V v * p) ≤ ∑ s, a s * o v s),
    Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (t * D) ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (fun l => (w l : ℝ)) (t * E - (∑ s, a s * m s : ℕ) / p))

def rename_relation (ρ : κ → MvPolynomial ι ℤ) (c : ℝ) : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) :=
  evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 D (fun i => symbol p 2 (ρ i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 c
end has_rational_expansion

variable {σ 𝒲 κ : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ} {o : 𝒲 → σ → ℝ}
  {D : ℕ} {E : ℝ} {V : 𝒲 → ℝ}

theorem base_submodule_le_filtration_one : flat_submodule_sup p w g m o D E V ≤ filtration_submodule_flat_filtration_submodules p w g m o D E V 1 := by
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => ?_
  refine le_iSup_of_le a (le_iSup_of_le (by simpa using h₁) (le_iSup_of_le (fun v => by simpa using h₂ v) ?_))
  simp

theorem one_in_filtration_zero_flat_filtration_submodules : (1 : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) ∈ filtration_submodule_flat_filtration_submodules p w g m o D E V 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp)
    (Submodule.mem_iSup_of_mem (fun v => by simp) ?_))
  exact Submodule.mem_span_singleton_mul.2
    ⟨1, Submodule.mem_inf.2 ⟨one_in_filtered_module_at_zero (by simp), one_in_filtered_module_at_zero (by simp)⟩, by simp⟩

theorem filtration_multiplicative_flat_filtration_submodules (i j : ℕ) :
    filtration_submodule_flat_filtration_submodules p w g m o D E V i * filtration_submodule_flat_filtration_submodules p w g m o D E V j ≤ filtration_submodule_flat_filtration_submodules p w g m o D E V (i + j) := by
  simp only [filtration_submodule_flat_filtration_submodules, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro b hb₁ hb₂ a ha₁ ha₂
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨q', hq', rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  obtain ⟨h_in_weight_le, h_in_weight_submodule_3⟩ := Submodule.mem_inf.1 hq'
  refine Submodule.mem_iSup_of_mem (a + b) (Submodule.mem_iSup_of_mem ?_ (Submodule.mem_iSup_of_mem ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    calc _ ≤ i * (p * D) + j * (p * D) := add_le_add ha₁ hb₁
      _ = (i + j) * (p * D) := by ring
  · intro v
    have h₁ := ha₂ v
    have h₂ := hb₂ v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · refine Submodule.mem_span_singleton_mul.2 ⟨q * q', Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · exact mem_ball_mono (le_of_eq (by push_cast; ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hq₁ h_in_weight_le)
    · refine mem_ball_mono (le_of_eq ?_) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hq₂ h_in_weight_submodule_3)
      simp only [Pi.add_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring

theorem filtration_le_valuation_bound (hg : ∀ s, (g s).totalDegree ≤ 2) (t : ℕ) :
    filtration_submodule_flat_filtration_submodules p w g m o D E V t ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (3 * t * D) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun _ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  have hG := product_in_valuation_ring_witt_valuation_ring_filtration (p := p) Finset.univ (ω := 1) (fun s => (symbol p 2 (g s)).coeff 0 ^ a s)
    (fun s => a s * (2 / p)) fun s _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (symbol_coeff_zero_in_val_filtered (g s) (hg s)) (a s)
  refine mem_ball_mono ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hG (Submodule.mem_inf.1 hq).1)
  have h₁' : (∑ s, (a s : ℝ)) ≤ t * (p * D) := by exact_mod_cast h₁
  rw [← Finset.sum_mul]
  have h₂ : (∑ s, (a s : ℝ)) * (2 / p) ≤ 2 * t * D :=
    calc (∑ s, (a s : ℝ)) * (2 / p) ≤ (t * (p * D)) * (2 / p) := mul_le_mul_of_nonneg_right h₁' (by positivity)
      _ = 2 * t * D := by field_simp
  have h₃ : (0 : ℝ) ≤ t * D := by positivity
  linarith

theorem auxiliary_submodule_mul_closed {ρ : κ → MvPolynomial ι ℤ} {c d : ℝ} {r q : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι} (hr : r ∈ rename_relation p D ρ c)
    (hq : q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 d) : r * q ∈ rename_relation p D ρ (c + d) := by
  have : rename_relation p D ρ c * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 d ≤ rename_relation p D ρ (c + d) := by
    rw [rename_relation, mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun x hx y hy => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hx hy)
  exact this (Submodule.mul_mem_mul hr hq)

theorem auxiliary_submodule_monotone {ρ : κ → MvPolynomial ι ℤ} {c c' : ℝ} (h : c ≤ c') : rename_relation p D ρ c ≤ rename_relation p D ρ c' :=
  mul_le_mul' le_rfl (mem_ball_mono h)

theorem auxiliary_submodule_le_truncated {ρ : κ → MvPolynomial ι ℤ} {k : ℕ} (hk : D ≤ k) {c : ℝ} (hc : c ≤ k) :
    rename_relation p D ρ c ≤ symbol_ideal_submodule p 2 k ρ :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (mem_ball_mono (by exact_mod_cast hk)))) (mem_ball_mono hc)

theorem beta_pow_bound (hg : ∀ s, (g s).totalDegree ≤ 2) {ρ : κ → MvPolynomial ι ℤ} {x : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι}
    (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D) (hx' : x ∈ flat_submodule_sup p w g m o D E V ⊔ symbol_ideal_submodule p 2 D ρ) (t : ℕ) :
    x ^ t ∈ filtration_submodule_flat_filtration_submodules p w g m o D E V t ⊔ rename_relation p D ρ (3 * t * D) := by
  induction t with
  | zero => exact Submodule.mem_sup_left (by simpa using one_in_filtration_zero_flat_filtration_submodules)
  | succ t ih =>
    obtain ⟨n, hn, r, hr, hnr⟩ := Submodule.mem_sup.1 ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx'
    have hz' : z ∈ rename_relation p D ρ D := hz
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h₁ : n * y ∈ filtration_submodule_flat_filtration_submodules p w g m o D E V (t + 1) := filtration_multiplicative_flat_filtration_submodules t 1 (Submodule.mul_mem_mul hn (base_submodule_le_filtration_one hy))
    have h₂ : z * n ∈ rename_relation p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      auxiliary_submodule_monotone (by push_cast; nlinarith) (auxiliary_submodule_mul_closed hz' (filtration_le_valuation_bound hg t hn))
    have h₃ : r * x ∈ rename_relation p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      auxiliary_submodule_monotone (by push_cast; nlinarith) (auxiliary_submodule_mul_closed hr hx)
    have e : x ^ (t + 1) = n * y + (z * n + r * x) := by
      rw [pow_succ, ← hnr, ← hyz]
      ring
    rw [e]
    exact add_mem (Submodule.mem_sup_left h₁) (add_mem (Submodule.mem_sup_right h₂) (Submodule.mem_sup_right h₃))

theorem filtration_finite_decomposition {g : Fin 6 → MvPolynomial ι ℤ} {m : Fin 6 → ℕ} {o : 𝒲 → Fin 6 → ℝ}
    (ho : ∀ v s, 0 ≤ o v s) (hg : ∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) {T k E' : ℕ}
    (hE : T * E ≤ E') (hk : 3 * T * D + 12 ≤ k) {use : Finset (Fin 6 → Fin (T * D + 1))}
    (use_membership_cond : ∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) :
    filtration_submodule_flat_filtration_submodules p w g m o D E V T ≤ ⨆ ψ ∈ use, Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {def_witt_coeff_power p 2 (∏ s, g s ^ (ψ s : ℕ))} *
      (weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (fun l => (w l : ℝ)) ((E' : ℝ) - (∑ s, (ψ s : ℕ) * m s : ℕ))) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  have hψ : ∀ s, a s / p < T * D + 1 := fun s => Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
    calc a s ≤ ∑ s, a s := Finset.single_le_sum (fun s _ => Nat.zero_le (a s)) (Finset.mem_univ s)
      _ ≤ T * (p * D) := h₁
      _ = p * (T * D) := by ring))
  let ψ : Fin 6 → Fin (T * D + 1) := fun s => ⟨a s / p, hψ s⟩
  have gauss_valuation_on_polynomials : ∀ s, a s = p * (ψ s : ℕ) + a s % p := fun s => (Nat.div_add_mod (a s) p).symm
  have hr : ∀ s, ((a s % p : ℕ) : ℝ) ≤ p := fun s => by exact_mod_cast (Nat.mod_lt _ hp0).le
  have hmem : ψ ∈ use := use_membership_cond ψ fun v => by
    have hle : ∑ s, (a s : ℝ) * o v s ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have ha : (a s : ℝ) = p * ((ψ s : ℕ) : ℝ) + ((a s % p : ℕ) : ℝ) := by exact_mod_cast gauss_valuation_on_polynomials s
      have := mul_le_mul_of_nonneg_right (hr s) (ho v s)
      rw [ha, add_mul]
      linarith
    have h₃ : (p : ℝ) * (T * V v) ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) :=
      calc (p : ℝ) * (T * V v) = T * (V v * p) := by ring
        _ ≤ _ := h₂ v
        _ ≤ _ := hle
    have h₄ := le_of_mul_le_mul_left h₃ hp
    linarith
  refine Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hmem ?_)
  refine Submodule.mem_span_singleton_mul.2
    ⟨(∏ s, (symbol p 2 (g s)).coeff 0 ^ (a s % p)) * q, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine mem_ball_mono ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (product_in_valuation_ring_witt_valuation_ring_filtration Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (2 / p))
      fun s _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (symbol_coeff_zero_in_val_filtered (g s) (hg s).1) _) hq₁)
    have norm_inv_two_real_le_one : ∀ s, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 2 := fun s =>
      calc ((a s % p : ℕ) : ℝ) * (2 / p) ≤ p * (2 / p) := mul_le_mul_of_nonneg_right (hr s) (by positivity)
        _ = 2 := by field_simp
    have hsum : ∑ s : Fin 6, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 12 :=
      calc _ ≤ ∑ _s : Fin 6, (2 : ℝ) := Finset.sum_le_sum fun s _ => norm_inv_two_real_le_one s
        _ = 12 := by norm_num
    have hk' : (3 * T * D + 12 : ℝ) ≤ k := by exact_mod_cast hk
    have rank_bound_inequality : (0 : ℝ) ≤ T * D := by positivity
    linarith
  · refine mem_ball_mono ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (product_in_valuation_ring_witt_valuation_ring_filtration Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (m s / p))
      fun s _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (symbol_coeff_zero_weighted_homogeneous_bound w (g s) (m s) (hg s).2) _) hq₂)
    have hsplit : ((∑ s, a s * m s : ℕ) : ℝ) =
        p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) + ∑ s, ((a s % p : ℕ) : ℝ) * m s := by
      have : ∑ s, a s * m s = p * ∑ s, (ψ s : ℕ) * m s + ∑ s, (a s % p) * m s := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        conv_lhs => rw [gauss_valuation_on_polynomials s]
        ring
      rw [this]
      push_cast
      ring
    have sum_mod_mul_eq_div : ∑ s, ((a s % p : ℕ) : ℝ) * (m s / p) = (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, sum_mod_mul_eq_div]
    have key : (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p + (T * E - (p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) +
        ∑ s, ((a s % p : ℕ) : ℝ) * m s) / p) = T * E - ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) := by
      field_simp
      ring
    linarith
  · have house_pow_le_pow_house : ∀ s, (symbol p 2 (g s)).coeff 0 ^ a s =
        def_witt_coeff_power p 2 (g s) ^ (ψ s : ℕ) * (symbol p 2 (g s)).coeff 0 ^ (a s % p) := fun s => by
      rw [← symbol_coeff_zero_pow_p_equals_witt, ← pow_mul, ← pow_add, ← gauss_valuation_on_polynomials s]
    have hb : def_witt_coeff_power p 2 (∏ s, g s ^ (ψ s : ℕ)) = ∏ s, def_witt_coeff_power p 2 (g s) ^ (ψ s : ℕ) := by
      simp only [def_witt_coeff_power, map_prod, map_pow]
    rw [hb, Finset.prod_congr rfl fun s _ => house_pow_le_pow_house s, Finset.prod_mul_distrib]
    ring

end flat_filtration_submodules

open flat_filtration_submodules in
theorem flat_main_theorem_flat_main_constructions : flat_filtration_submodules := by
  intro p _ ι κ 𝒲 w ρ g m o D T k E' E V Λ P use ho hg hΛ hmem hE hk use_membership_cond
  have hx := beta_pow_bound (fun s => (hg s).1) hΛ hmem T
  have house_pow_le_pow_house : def_witt_coeff_power p 2 (Λ ^ T) * P ^ T = (def_witt_coeff_power p 2 Λ * P) ^ T := by
    rw [mul_pow]
    simp only [def_witt_coeff_power, map_pow]
  unfold compatible_extension
  rw [house_pow_le_pow_house]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [pow_zero]
    exact Submodule.mem_sup_left (filtration_finite_decomposition ho hg hE hk use_membership_cond one_in_filtration_zero_flat_filtration_submodules)
  · have mul_ineq : D ≤ k := by nlinarith
    have hc : (3 * (T : ℝ) *    D) ≤ k := by exact_mod_cast (by omega : 3 * T * D ≤ k)
    exact sup_le_sup (filtration_finite_decomposition   ho hg hE hk use_membership_cond) (auxiliary_submodule_le_truncated mul_ineq hc) hx

end bounded_height_framework.Flat.paired_orthogonality
