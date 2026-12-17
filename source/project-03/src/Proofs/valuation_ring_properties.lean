module
public import Proofs.derivation_span_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

section main_bad_set_prop_height_bound_main_4
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

private theorem val_equals_phi (y : z.A) : z.val y = z.φ y := by simp [pointed_stalk_hom.val, y.2]

private theorem add_preserves_val {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  have h := val_equals_phi z (⟨a, ha⟩ + ⟨b, hb⟩)
  rw [map_add] at h
  exact h.trans (congrArg₂ _ (val_equals_phi z ⟨a, ha⟩).symm (val_equals_phi z ⟨b, hb⟩).symm)

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  have h := val_equals_phi z (⟨a, ha⟩ * ⟨b, hb⟩)
  rw [map_mul] at h
  exact h.trans (congrArg₂ _ (val_equals_phi z ⟨a, ha⟩).symm (val_equals_phi z ⟨b, hb⟩).symm)

private theorem val_int_eq_int (n : ℤ) : z.val (n : K) = n := by
  have h := val_equals_phi z (n : z.A)
  rw [map_intCast] at h
  simpa using h

private theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val (0 : K) = 0 := by
  simpa using val_int_eq_int z 0

private theorem valuation_preserves_finite_sum {α : Type} (s : Finset α) (a : α → K) (h : ∀ x, a x ∈ z.A) :
    z.val (∑ x ∈ s, a x) = ∑ x ∈ s, z.val (a x) := by
  classical
  refine Finset.induction_on s (by simpa using valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z) ?_
  intro x s hx ih
  rw [Finset.sum_insert hx, Finset.sum_insert hx, add_preserves_val z (h x) (sum_mem fun y _ => h y), ih]

end main_bad_set_prop_height_bound_main_4

private theorem rational_in_val_ring (𝒢 : Germ ℚ) (r : ℚ) : (r : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (r : 𝒢.K) = r := by
  have hden : ((r.den : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have h_val_lt_one_10 : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) = r.den := by simpa using val_int_eq_int 𝒢.z r.den
  have moller_character_formula : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hinv := 𝒢.isLocal _ hden (by rw [h_val_lt_one_10]; exact moller_character_formula)
  have hnum : ((r.num : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have hr : (r : 𝒢.K) = (r.num : 𝒢.K) * ((r.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  have hv1 : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) * 𝒢.z.val (((r.den : ℤ) : 𝒢.K)⁻¹) = 1 := by
    rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z hden hinv, mul_inv_cancel₀ (by exact_mod_cast r.den_nz)]
    simpa using val_int_eq_int 𝒢.z (K := 𝒢.K) 1
  rw [h_val_lt_one_10] at hv1
  refine ⟨hr ▸ mul_mem hnum hinv, ?_⟩
  rw [hr, valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z hnum hinv, val_int_eq_int, eq_inv_of_mul_eq_one_right hv1]
  rw [← div_eq_mul_inv]
  exact Rat.num_div_den r

section has_rational_expansion
variable {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K)

private def filtered_submodule_level_n (n : ℕ) : Submodule ℚ (ν → K) :=
  Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length ≤ n ∧ x = fold_derivations v ℓ ∘ Ψ}

private theorem derivation_list_cons_recursion (i : κ) (ℓ : List κ) (g : K) :
    fold_derivations v (i :: ℓ) g = v i (fold_derivations v ℓ g) := rfl

private theorem smul_sum_pointwise [Fintype κ] (c : κ → ℚ) (y : K) :
    (∑ a, (c a : K) • v a) y = ∑ a, (c a : K) * v a y := by
  simp [Derivation.smul_apply]

private theorem derivation_increases_filtration [Fintype κ] {n : ℕ} (d : Derivation ℚ K K) (c : κ → ℚ)
    (hd : ∀ y, d y = ∑ a, (c a : K) * v a y) {g : ν → K} (hg : g ∈ filtered_submodule_level_n v Ψ n) :
    ⇑d ∘ g ∈ filtered_submodule_level_n v Ψ (n + 1) := by
  have key : filtered_submodule_level_n v Ψ n ≤ (filtered_submodule_level_n v Ψ (n + 1)).comap (d.toLinearMap.compLeft ν) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ℓ, hℓ, rfl⟩
    have h : d.toLinearMap.compLeft ν (fold_derivations v ℓ ∘ Ψ) =
        ∑ a, c a • (fold_derivations v (a :: ℓ) ∘ Ψ) := by
      funext l
      change d (fold_derivations v ℓ (Ψ l)) = _
      rw [hd]
      simp [Finset.sum_apply, Rat.smul_def, derivation_list_cons_recursion]
    simp only [SetLike.mem_coe, Submodule.mem_comap, h]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a :: ℓ, by simp; omega, rfl⟩)
  exact key hg

private theorem level_n_in_level_N {n N : ℕ} (h : n < N) {g : ν → K} (hg : g ∈ filtered_submodule_level_n v Ψ n) :
    g ∈ derivation_span_submodule v Ψ N := by
  have key : filtered_submodule_level_n v Ψ n ≤ (derivation_span_submodule v Ψ N).restrictScalars ℚ := Submodule.span_le.mpr (by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact Submodule.subset_span ⟨ℓ, by omega, rfl⟩)
  exact key hg

private theorem matrix_transform_in_filtration [Fintype κ] (E : Matrix κ κ ℚ) (ℓ : List κ) :
    fold_derivations (fun i => ∑ b, (E i b : K) • v b) ℓ ∘ Ψ ∈ filtered_submodule_level_n v Ψ ℓ.length := by
  induction ℓ with
  | nil => exact Submodule.subset_span ⟨[], le_rfl, rfl⟩
  | cons i ℓ ih => exact derivation_increases_filtration v Ψ _ (E i) (smul_sum_pointwise v (E i)) ih

end has_rational_expansion

section manifold_structure
variable (𝒢 : Germ ℚ) {κ ν : Type} [Fintype ν] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)

omit [Fintype ν] in
private theorem val_of_filtration_element {j n : ℕ}
    (hA : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, fold_derivations v ℓ (Ψ l) ∈ 𝒢.z.A) (hn : n ≤ j)
    {g : ν → 𝒢.K} (hg : g ∈ filtered_submodule_level_n v Ψ n) :
    (∀ l, g l ∈ 𝒢.z.A) ∧ ∀ N, n < N → 𝒢.z.val ∘ g ∈ 𝒢.germ_rational_submodule v Ψ N := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ℓ, hℓ, rfl⟩ := hx
    exact ⟨fun l => hA ℓ (hℓ.trans hn) l, fun N hN => Submodule.subset_span ⟨ℓ, by omega, rfl⟩⟩
  | zero =>
    refine ⟨fun _ => zero_mem _, fun N _ => ?_⟩
    have h0 : 𝒢.z.val ∘ (0 : ν → 𝒢.K) = 0 := funext fun _ => valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations 𝒢.z
    rw [h0]
    exact zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨fun l => add_mem (hx.1 l) (hy.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (x + y) = 𝒢.z.val ∘ x + 𝒢.z.val ∘ y :=
      funext fun l => add_preserves_val 𝒢.z (hx.1 l) (hy.1 l)
    rw [h]
    exact add_mem (hx.2 N hN) (hy.2 N hN)
  | smul r x _ hx =>
    have hr := rational_in_val_ring 𝒢 r
    have hm : ∀ l, (r • x) l = (r : 𝒢.K) * x l := fun l => by simp [Rat.smul_def]
    refine ⟨fun l => by rw [hm]; exact mul_mem hr.1 (hx.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (r • x) = r • (𝒢.z.val ∘ x) := funext fun l => by
      rw [Function.comp_apply, hm, valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z hr.1 (hx.1 l), hr.2]
      simp
    rw [h]
    exact Submodule.smul_mem _ r (hx.2 N hN)

private theorem derivation_val_matrix_identity {N m : ℕ} (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ)
    (d : Derivation ℚ 𝒢.K 𝒢.K)
    (hQ : ∀ x ∈ derivation_span_submodule v Ψ N, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b)
    (hb : ∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.germ_rational_submodule v Ψ N)
    (bound_le_t : ∀ i l, b i l ∈ 𝒢.z.A) (h_d_in_a : ∀ i l, d (b i l) ∈ 𝒢.z.A)
    {g : ν → 𝒢.K} (hg : g ∈ derivation_span_submodule v Ψ N) (hgA : ∀ l, g l ∈ 𝒢.z.A) (h_deriv_in_a : ∀ l, d (g l) ∈ 𝒢.z.A) :
    𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) ∈ 𝒢.germ_rational_submodule v Ψ N := by
  obtain ⟨y, hy⟩ : ∃ y : Fin m → 𝒢.K, y = fun i => ∑ l, g l * (Q l i : 𝒢.K) := ⟨_, rfl⟩
  have bounded_section_degree : ∀ l i, ((Q l i : ℤ) : 𝒢.K) ∈ 𝒢.z.A := fun _ _ => intCast_mem _ _
  have hyA : ∀ i, y i ∈ 𝒢.z.A := fun i => by
    rw [hy]
    exact sum_mem fun l _ => mul_mem (hgA l) (bounded_section_degree l i)
  have hdy : ∀ i, d (y i) = ∑ l, (Q l i : 𝒢.K) * d (g l) := fun i => by
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, Derivation.map_intCast, smul_zero, zero_add, smul_eq_mul]
  have dy_in_gz_a : ∀ i, d (y i) ∈ 𝒢.z.A := fun i => by
    rw [hdy]
    exact sum_mem fun l _ => mul_mem (bounded_section_degree l i) (h_deriv_in_a l)
  have hvy : ∀ i, 𝒢.z.val (y i) = ((𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ)) i := fun i => by
    rw [hy, valuation_preserves_finite_sum 𝒢.z _ _ fun l => mul_mem (hgA l) (bounded_section_degree l i)]
    simp only [vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (hgA l) (bounded_section_degree l i), val_int_eq_int]
  have hgl : ∀ l, g l = ∑ i, y i * b i l := fun l => by
    have h := congrFun (hQ g hg) l
    rw [hy]
    simpa [vecMul, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h
  have log_height_bound_2 : ∀ i l, y i * b i l ∈ 𝒢.z.A := fun i l => mul_mem (hyA i) (bound_le_t i l)
  have z_a_membership : ∀ i l, y i * d (b i l) + b i l * d (y i) ∈ 𝒢.z.A := fun i l =>
    add_mem (mul_mem (hyA i) (h_d_in_a i l)) (mul_mem (bound_le_t i l) (dy_in_gz_a i))
  have z_val_eq : ∀ l, 𝒢.z.val (d (g l)) =
      ∑ i, (𝒢.z.val (y i) * 𝒢.z.val (d (b i l)) + 𝒢.z.val (b i l) * 𝒢.z.val (d (y i))) :=
        fun l => by
    have h : d (g l) = ∑ i, (y i * d (b i l) + b i l * d (y i)) := by
      conv_lhs => rw [hgl l]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h, valuation_preserves_finite_sum 𝒢.z _ _ fun i => z_a_membership i l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_preserves_val 𝒢.z (mul_mem (hyA i) (h_d_in_a i l)) (mul_mem (bound_le_t i l) (dy_in_gz_a i)),
      valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (hyA i) (h_d_in_a i l), valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (bound_le_t i l) (dy_in_gz_a i)]
  have heq : 𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) =
      ∑ i, 𝒢.z.val (d (y i)) • (𝒢.z.val ∘ b i) := by
    have hv' : (𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ) = fun i => 𝒢.z.val (y i) :=
      funext fun i => (hvy i).symm
    funext l
    rw [← vecMul_vecMul, hv']
    simp only [Pi.sub_apply, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [z_val_eq l]
    simp only [vecMul, dotProduct, Matrix.of_apply]
    rw [Finset.sum_add_distrib, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)

end manifold_structure

private theorem padicNorm_sum_le {q : ℕ} [Fact q.Prime] {α : Type} (s : Finset α) (F : α → ℚ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ a ∈ s, (padicNorm q (F a) : ℝ) ≤ B) :
    (padicNorm q (∑ a ∈ s, F a) : ℝ) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc (padicNorm q (F a + ∑ x ∈ s, F x) : ℝ)
        ≤ max (padicNorm q (F a) : ℝ) (padicNorm q (∑ x ∈ s, F x) : ℝ) := by
          exact_mod_cast padicNorm.nonarchimedean
      _ ≤ B := max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem germ_derivatives_approximation_bound (h_ball_def : rational_smallness_equivalence) (𝒢 : Germ ℚ) (j : ℕ) {ι κ ν : Type}
    [Finite ι] [Fintype κ] [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ)
    (hf : ∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A)
    (hΨ : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, fold_derivations v ℓ (Ψ l) ∈ 𝒢.z.A)
    (hch : ∀ i ≤ j, 𝒢.germ_basis_condition f v Ψ i) (hε : 0 ≤ ε)
    (hE : ∀ i, witt_coefficient_filter_condition w ε (𝒢.z.val ∘ f) ((E * 𝒢.prodLift_x v f) i))
    (hM : ∀ l, weighted_norm_adelic_transcendence_setup w (𝒢.z.val (Ψ l)) ≤ M) (ℓ : List κ) (hℓ : ℓ.length ≤ j) :
    ∃ x : ν → ℚ,
      x - 𝒢.z.val ∘ fold_derivations (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.germ_rational_submodule v Ψ ℓ.length ∧
        ∀ l, weighted_norm_adelic_transcendence_setup w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length := by
  classical
  have := Fintype.ofFinite ι
  set e : κ → Derivation ℚ 𝒢.K 𝒢.K := fun i => ∑ b, (E i b : 𝒢.K) • v b with he
  induction ℓ with
  | nil =>
    refine ⟨𝒢.z.val ∘ Ψ, ?_, fun l => by simpa using hM l⟩
    have h0 : 𝒢.z.val ∘ Ψ - 𝒢.z.val ∘ fold_derivations e [] ∘ Ψ = 0 := sub_self _
    rw [h0]
    exact zero_mem _
  | cons i mirror_pair_fn ih =>
    have hn : mirror_pair_fn.length + 1 ≤ j := by simpa using hℓ
    obtain ⟨x', h_exists_x, h_x_exists_4⟩ := ih (by omega)
    obtain ⟨m, b, Q, hm, hQ, hb, hbf, h_q_plus_one_bound⟩ := hch (mirror_pair_fn.length + 1) hn w
    choose k c orthogonality_condition using hbf
    have hd : ∀ y, e i y = ∑ a, (E i a : 𝒢.K) * v a y := smul_sum_pointwise v (E i)
    have rank_composition_eq : ∀ i' l, b i' l = f (k i' l) - c i' l := fun i' l => by
      rw [← (orthogonality_condition i' l).1]; ring
    have bound_le_t : ∀ i' l, b i' l ∈ 𝒢.z.A := fun i' l => by
      rw [rank_composition_eq]; exact sub_mem (hf _).1 (intCast_mem _ _)
    have h_in_z_2 : ∀ k', e i (f k') ∈ 𝒢.z.A := fun k' => by
      rw [hd]; exact sum_mem fun a _ => mul_mem (rational_in_val_ring 𝒢 _).1 ((hf k').2.2 a)
    have hdb : ∀ i' l, e i (b i' l) = e i (f (k i' l)) := fun i' l => by
      rw [rank_composition_eq, map_sub, Derivation.map_intCast, sub_zero]
    have h_d_in_a : ∀ i' l, e i (b i' l) ∈ 𝒢.z.A := fun i' l => by rw [hdb]; exact h_in_z_2 _
    have h_galois_approx_val : ∀ k', 𝒢.z.val (e i (f k')) = (E * 𝒢.prodLift_x v f) i k' := fun k' => by
      rw [hd, valuation_preserves_finite_sum 𝒢.z _ _ fun a => mul_mem (rational_in_val_ring 𝒢 _).1 ((hf k').2.2 a),
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (rational_in_val_ring 𝒢 _).1 ((hf k').2.2 a), (rational_in_val_ring 𝒢 _).2]
      rfl
    have h_galois_scaling : ∀ i' l, 𝒢.z.val (e i (b i' l)) = (E * 𝒢.prodLift_x v f) i (k i' l) := fun i' l => by
      rw [hdb, h_galois_approx_val]
    set P : Matrix ν ν ℚ := Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i' l => 𝒢.z.val (e i (b i' l))
      with hP
    have key : ∀ n, n ≤ mirror_pair_fn.length → ∀ g ∈ filtered_submodule_level_n v Ψ n,
        𝒢.z.val ∘ (⇑(e i) ∘ g) - (𝒢.z.val ∘ g) ᵥ* P ∈ 𝒢.germ_rational_submodule v Ψ (mirror_pair_fn.length + 1) ∧
          𝒢.z.val ∘ (⇑(e i) ∘ g) ∈ 𝒢.germ_rational_submodule v Ψ (n + 2) := by
      intro n hnl g hg
      have main_theorem_assembly_3 := derivation_increases_filtration v Ψ (e i) (E i) hd hg
      have coeff_eval_eq := val_of_filtration_element 𝒢 v Ψ hΨ (by omega) hg
      have filtration_val := val_of_filtration_element 𝒢 v Ψ hΨ (by omega) main_theorem_assembly_3
      exact ⟨derivation_val_matrix_identity 𝒢 v Ψ (N := mirror_pair_fn.length + 1) b Q (e i) hQ hb bound_le_t h_d_in_a
        (level_n_in_level_N v Ψ (by omega) hg) coeff_eval_eq.1 filtration_val.1, filtration_val.2 (n + 2) (by omega)⟩
    have is_unit_preserved_under_ring_map : 𝒢.germ_rational_submodule v Ψ mirror_pair_fn.length ≤
        (𝒢.germ_rational_submodule v Ψ (mirror_pair_fn.length + 1)).comap (Matrix.vecMulLinear P) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨h_witness_89, h_witness_65, rfl⟩
      have hk := key h_witness_89.length (by omega) _ (Submodule.subset_span ⟨h_witness_89, le_rfl, rfl⟩)
      simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.vecMulLinear_apply]
      rw [← sub_sub_cancel (𝒢.z.val ∘ (⇑(e i) ∘ (fold_derivations v h_witness_89 ∘ Ψ)))
        ((𝒢.z.val ∘ (fold_derivations v h_witness_89 ∘ Ψ)) ᵥ* P)]
      exact sub_mem (Submodule.span_mono (by
        rintro _ ⟨h_prime, ell_i0_ne_zero, rfl⟩; exact ⟨h_prime, by omega, rfl⟩) hk.2) hk.1
    have hY := matrix_transform_in_filtration v Ψ E mirror_pair_fn
    have h_commutator_mem := (key mirror_pair_fn.length le_rfl _ hY).1
    refine ⟨x' ᵥ* P, ?_, ?_⟩
    · have hsplit : x' ᵥ* P - 𝒢.z.val ∘ fold_derivations e (i :: mirror_pair_fn) ∘ Ψ =
          (x' - 𝒢.z.val ∘ fold_derivations e mirror_pair_fn ∘ Ψ) ᵥ* P -
            (𝒢.z.val ∘ (⇑(e i) ∘ (fold_derivations e mirror_pair_fn ∘ Ψ)) - (𝒢.z.val ∘ fold_derivations e mirror_pair_fn ∘ Ψ) ᵥ* P) := by
        rw [Matrix.sub_vecMul]
        have : 𝒢.z.val ∘ fold_derivations e (i :: mirror_pair_fn) ∘ Ψ = 𝒢.z.val ∘ (⇑(e i) ∘ (fold_derivations e mirror_pair_fn ∘ Ψ)) := rfl
        rw [this]
        abel
      rw [hsplit, List.length_cons]
      exact sub_mem (is_unit_preserved_under_ring_map h_exists_x) h_commutator_mem
    · intro l
      have hxl : (x' ᵥ* P) l =
          ∑ i', (∑ l', x' l' * (Q l' i' : ℚ)) * (E * 𝒢.prodLift_x v f) i (k i' l) := by
        rw [hP, ← vecMul_vecMul]
        simp only [vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, h_galois_scaling]
      have hball := fun i' => ((h_ball_def ι (𝒢.z.val ∘ f) (fun k' => (hf k').2.1)).2 w ε _).1 (hE i)
        (k i' l) |>.1 (orthogonality_condition i' l).2
      rw [hxl, List.length_cons]
      rcases w with _ | q
      ·
        simp only [weighted_norm_adelic_transcendence_setup, Option.elim] at h_x_exists_4 hball ⊢
        set B := M * ((card ν : ℝ) * ε) ^ mirror_pair_fn.length with hB
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (h_x_exists_4 l)
        have hypothesis_name : ∀ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| ≤ B := fun i' => by
          have hQi : ∑ l', |((Q l' i' : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h_q_plus_one_bound rfl i'
          push_cast
          calc |∑ l', (x' l' : ℝ) * ((Q l' i' : ℤ) : ℝ)|
              ≤ ∑ l', |(x' l' : ℝ)| * |((Q l' i' : ℤ) : ℝ)| := by
                simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun l' => (x' l' : ℝ) *
                  ((Q l' i' : ℤ) : ℝ)) Finset.univ
            _ ≤ ∑ l', B * |((Q l' i' : ℤ) : ℝ)| :=
                Finset.sum_le_sum fun l' _ => mul_le_mul_of_nonneg_right (h_x_exists_4 l') (abs_nonneg _)
            _ = B * ∑ l', |((Q l' i' : ℤ) : ℝ)| := (Finset.mul_sum _ _ _).symm
            _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQi hB0
            _ = B := mul_one B
        rw [Rat.cast_sum]
        simp only [Rat.cast_mul]
        calc |∑ i', ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.prodLift_x v f) i (k i' l) : ℝ)|
            ≤ ∑ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| *
                |((E * 𝒢.prodLift_x v f) i (k i' l) : ℝ)| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i' =>
                ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.prodLift_x v f) i (k i' l) : ℝ))
                Finset.univ
          _ ≤ ∑ _i' : Fin m, B * ε :=
              Finset.sum_le_sum fun i' _ => mul_le_mul (hypothesis_name i') (hball i') (abs_nonneg _) hB0
          _ = m * (B * ε) := by simp
          _ ≤ card ν * (B * ε) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hB0 hε)
          _ = M * ((card ν : ℝ) * ε) ^ (mirror_pair_fn.length + 1) := by rw [hB]; ring
      ·
        have : Fact (q : ℕ).Prime := ⟨q.2⟩
        simp only [weighted_norm_adelic_transcendence_setup, Option.elim, one_pow, mul_one] at h_x_exists_4 hball ⊢
        have omega1_relation : 0 ≤ M := le_trans (by exact_mod_cast padicNorm.nonneg _) (h_x_exists_4 l)
        refine padicNorm_sum_le _ _ omega1_relation fun i' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        refine le_trans (mul_le_mul ?_ (hball i') (by exact_mod_cast padicNorm.nonneg _) omega1_relation)
          (mul_one M).le
        refine padicNorm_sum_le _ _ omega1_relation fun l' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        calc ((padicNorm q (x' l') : ℚ) : ℝ) * ((padicNorm q (Q l' i' : ℚ) : ℚ) : ℝ) ≤ M * 1 :=
              mul_le_mul (h_x_exists_4 l') (by exact_mod_cast padicNorm.of_int _)
                (by exact_mod_cast padicNorm.nonneg _) omega1_relation
          _ = M := mul_one M

public theorem main_result_implies_implication_chain : implication_chain_germ_approximation := by
  intro _ h_ball_def 𝒢 j ι κ ν _ _ _ _ f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ
  exact germ_derivatives_approximation_bound h_ball_def 𝒢 j f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ

end bounded_height_framework.V.height_bound_roth_theorem
