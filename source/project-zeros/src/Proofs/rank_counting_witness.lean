module
public import Proofs.combinatorial_witness_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.sub_base_case

variable {ι X J : Type} [Fintype X] [Fintype J]

def u0_lower_bound (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}

lemma spec_index_bounded_by_r (f : X → ℕ) (x : X) : u0_lower_bound f x ≤ card X := by
  exact Finset.card_le_univ _

lemma rank_via_strictly_monotone_bijection {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : u0_lower_bound f x = q x := by
  have key : ∀ y, f y < f x ↔ q y < q x := fun y => by
    simpa using h.lt_iff_lt (a := q y) (b := q x)
  unfold u0_lower_bound
  simp_rw [key]
  rw [Finset.card_equiv q (t := Finset.Iio (q x)) (by simp), Fin.card_Iio]

lemma injective_induces_strictly_monotone_bijection {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := Fintype.equivFinOfCardEq hm
  let g : Fin m → ℕ := fun i => f (e.symm i)
  refine ⟨e.trans (Tuple.sort g).symm, Monotone.strictMono_of_injective ?_ ?_⟩
  · exact Tuple.monotone_sort g
  · exact fun i j hij => (Tuple.sort g).injective (e.symm.injective (hf hij))

lemma mixed_radix_comparison_combinatorial_witness_bounds {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  constructor
  · intro hlt
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (b + 1) * W ≤ a * W := Nat.mul_le_mul_right _ hab
      nlinarith
  · rintro (hab | ⟨rfl, hee⟩)
    · have : (a + 1) * W ≤ b * W := Nat.mul_le_mul_right _ hab
      nlinarith
    · omega

omit [Fintype X] in
lemma mixed_radix_injective {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := by
  intro x y hxy
  apply he
  have hm : ∀ z, (k z * W + e z) % W = e z := fun z => by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hW z)]
  rw [← hm x, ← hm y]
  exact congrArg (· % W) hxy

private lemma sum_inl_preserved {κ₁ κ₂ : Type} {f : (κ₁ → F) → F} (hf : depends_on_single_coord f) :
    depends_on_single_coord fun y : κ₁ ⊕ κ₂ → F => f fun i => y (.inl i) := by
  obtain ⟨i, φ, h⟩ := hf
  exact ⟨.inl i, φ, fun y => h _⟩

private lemma projection_is_monotone {κ : Type} (j : κ) : depends_on_single_coord fun y : κ → F => y j := ⟨j, id, fun _ => rfl⟩

private lemma constant_map_is_linear {κ : Type} [Nonempty κ] (c : F) : depends_on_single_coord fun _ : κ → F => c :=
  ⟨Classical.arbitrary κ, fun _ => c, fun _ => rfl⟩

private lemma unique_encoding_characterization {h w n : ℕ} (hn : card X = n + 1) (hX : n + 1 < 2 ^ w) {e : X → ℕ} (he : e.Injective)
    (hw : ∀ z, e z < 2 ^ w) (ceil_t_pow : X → Fin h → F) (pp : X → Fin w → F) (L : Fin (n + 1) → Fin h ⊕ Fin w → F)
    (q : X ≃ Fin (n + 1)) (hq : StrictMono fun i => fin_function_fin_equiv_combinatorics (ceil_t_pow (q.symm i)) * 2 ^ w + e (q.symm i)) :
    ((∀ z, fin_function_fin_equiv_combinatorics (pp z) < n + 1) ∧
      (∀ i : Fin n, fin_function_fin_equiv_combinatorics (fun a => L i.castSucc (.inl a)) * 2 ^ w + fin_function_fin_equiv_combinatorics (fun a => L i.castSucc (.inr a)) <
        fin_function_fin_equiv_combinatorics (fun a => L i.succ (.inl a)) * 2 ^ w + fin_function_fin_equiv_combinatorics (fun a => L i.succ (.inr a))) ∧
      ∀ j j' : X ⊕ Fin (n + 1), Sum.elim pp (fun i : Fin (n + 1) => inv_fun_decode w i) j = Sum.elim pp (fun i : Fin (n + 1) => inv_fun_decode w i) j' →
        Sum.elim (fun z => Sum.elim (ceil_t_pow z) (inv_fun_decode w (e z))) L j =
          Sum.elim (fun z => Sum.elim (ceil_t_pow z) (inv_fun_decode w (e z))) L j') ↔
    (L = fun i => Sum.elim (ceil_t_pow (q.symm i)) (inv_fun_decode w (e (q.symm i)))) ∧
      ∀ z, fin_function_fin_equiv_combinatorics (pp z) = u0_lower_bound (fun z => fin_function_fin_equiv_combinatorics (ceil_t_pow z) * 2 ^ w + e z) z := by
  have tendsto_v : ∀ i : Fin (n + 1), fin_function_fin_equiv_combinatorics (inv_fun_decode w i) = i := fun i => binary_inverse_left (by omega)
  have h_valuation_bound_18 : ∀ z, fin_function_fin_equiv_combinatorics (inv_fun_decode w (e z)) = e z := fun z => binary_inverse_left (hw z)
  have hpq : ∀ z, u0_lower_bound (fun z => fin_function_fin_equiv_combinatorics (ceil_t_pow z) * 2 ^ w + e z) z = q z := rank_via_strictly_monotone_bijection q hq
  constructor
  · rintro ⟨h1, h2, h3⟩
    let π : X → Fin (n + 1) := fun z => ⟨fin_function_fin_equiv_combinatorics (pp z), h1 z⟩
    have h_selector_def : ∀ z, pp z = inv_fun_decode w (π z) := fun z => encoding_injective_combinatorics (by rw [tendsto_v])
    have hL : ∀ z, L (π z) = Sum.elim (ceil_t_pow z) (inv_fun_decode w (e z)) := fun z =>
      (h3 (.inl z) (.inr (π z)) (by simpa using h_selector_def z)).symm
    have hπ : π.Injective := fun z z' z_decomposition => by
      have := congrArg (fun v => fin_function_fin_equiv_combinatorics fun a => v (Sum.inr a)) ((hL z).symm.trans ((congrArg L z_decomposition).trans (hL z')))
      simp only [Sum.elim_inr] at this
      rw [h_valuation_bound_18, h_valuation_bound_18] at this
      exact he this
    let Q := Equiv.ofBijective π ((Fintype.bijective_iff_injective_and_card π).2 ⟨hπ, by simp [hn]⟩)
    have algebra_map_mem_2 : ∀ z, fin_function_fin_equiv_combinatorics (fun a => L (π z) (.inl a)) * 2 ^ w + fin_function_fin_equiv_combinatorics (fun a => L (π z) (.inr a)) =
        fin_function_fin_equiv_combinatorics (ceil_t_pow z) * 2 ^ w + e z := fun z => by
      simp only [hL z, Sum.elim_inl, Sum.elim_inr]
      rw [h_valuation_bound_18]
    have hQ : StrictMono fun i => fin_function_fin_equiv_combinatorics (ceil_t_pow (Q.symm i)) * 2 ^ w + e (Q.symm i) := by
      have hm := (Fin.strictMono_iff_lt_succ
        (f := fun i => fin_function_fin_equiv_combinatorics (fun a => L i (.inl a)) * 2 ^ w + fin_function_fin_equiv_combinatorics (fun a => L i (.inr a)))).2 h2
      have hs : ∀ i, fin_function_fin_equiv_combinatorics (ceil_t_pow (Q.symm i)) * 2 ^ w + e (Q.symm i) =
          fin_function_fin_equiv_combinatorics (fun a => L i (.inl a)) * 2 ^ w + fin_function_fin_equiv_combinatorics (fun a => L i (.inr a)) := fun i => by
        rw [← algebra_map_mem_2]; exact congrArg (fun i => fin_function_fin_equiv_combinatorics (fun a => L i (.inl a)) * 2 ^ w + fin_function_fin_equiv_combinatorics (fun a => L i (.inr a)))
          (Q.apply_symm_apply i)
      intro i j hij
      simp only [hs]
      exact hm hij
    have h_pi : ∀ z, π z = q z := fun z => Fin.ext ((rank_via_strictly_monotone_bijection Q hQ z).symm.trans (hpq z))
    refine ⟨funext fun i => ?_, fun z => by rw [hpq]; exact congrArg Fin.val (h_pi z)⟩
    have := hL (q.symm i)
    rwa [h_pi, q.apply_symm_apply] at this
  · rintro ⟨rfl, hp⟩
    have hpq' : ∀ z, fin_function_fin_equiv_combinatorics (pp z) = q z := fun z => (hp z).trans (hpq z)
    refine ⟨fun z => by rw [hpq']; exact (q z).isLt, fun i => ?_, ?_⟩
    · have := Fin.strictMono_iff_lt_succ.1 hq i
      simpa [h_valuation_bound_18] using this
    · rintro (z | i) (z' | i') hj <;> simp only [Sum.elim_inl, Sum.elim_inr] at hj ⊢
      · rw [q.injective (Fin.ext ((hpq' z).symm.trans ((congrArg fin_function_fin_equiv_combinatorics hj).trans (hpq' z'))))]
      · rw [← Fin.ext ((hpq' z).symm.trans ((congrArg fin_function_fin_equiv_combinatorics hj).trans (tendsto_v i'))), q.symm_apply_apply]
      · rw [← Fin.ext ((hpq' z').symm.trans ((congrArg fin_function_fin_equiv_combinatorics hj).symm.trans (tendsto_v i))), q.symm_apply_apply]
      · rw [Fin.ext ((tendsto_v i).symm.trans ((congrArg fin_function_fin_equiv_combinatorics hj).trans (tendsto_v i')))]

lemma bounded_complexity_linear_encoding {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, depends_on_single_coord (k · z i))
    (hp : ∀ z i, depends_on_single_coord (p · z i)) : expressible_by_small_circuit_val (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      of_submodule (∀ z, fin_function_fin_equiv_combinatorics (p x z) = u0_lower_bound (fun z => fin_function_fin_equiv_combinatorics (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with hXe | ⟨⟨z0⟩⟩
  · refine polynomial_characterization_circuit_complexity_encoding.2 ⟨Empty, Empty, inferInstance, inferInstance, nofun, nofun, by simp, by simp, fun x => ?_⟩
    simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := ⟨card X - 1, by have := Fintype.card_pos_iff.2 ⟨z0⟩; omega⟩
  have hX' : n + 1 < 2 ^ w := hn ▸ hX
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hX'
  have : Nonempty ι := by obtain ⟨i, -, -⟩ := hp z0 ⟨0, hw0⟩; exact ⟨i⟩
  let B := Fin (n + 1) × (Fin h ⊕ Fin w)
  let evaluated_family_in_kernel : (ι ⊕ B → F) → ι → F := fun y i => y (.inl i)
  let L : (ι ⊕ B → F) → Fin (n + 1) → Fin h ⊕ Fin w → F := fun y i c => y (.inr (i, c))
  have lp : ∀ z j, depends_on_single_coord fun y : ι ⊕ B → F => p (evaluated_family_in_kernel y) z j := fun z j => sum_inl_preserved (hp z j)
  have valuation_extension_property_via_adjoin : ∀ z j, depends_on_single_coord fun y : ι ⊕ B → F => k (evaluated_family_in_kernel y) z j := fun z j => sum_inl_preserved (hk z j)
  have lL : ∀ i c, depends_on_single_coord fun y : ι ⊕ B → F => L y i c := fun i c => projection_is_monotone _
  have lc : ∀ c : F, depends_on_single_coord fun _ : ι ⊕ B → F => c := constant_map_is_linear
  have t1 : expressible_by_small_circuit_val (card X * (5 * w + 1)) fun y => of_submodule (∀ z, fin_function_fin_equiv_combinatorics (p (evaluated_family_in_kernel y) z) < n + 1) := by
    refine universal_quantifier_measure_bound fun z => measurable_congr_circuit_complexity_encoding (h_sum_indicator_eq.vector_comparison_complexity w (a := fun y => p (evaluated_family_in_kernel y) z) (b := fun _ => inv_fun_decode w (n + 1))
      (ci := fun _ => 0) (co := fun _ => 1) (lp z) (fun _ => lc _) (lc _) (lc _)) fun y => prop_to_field_indicator_iff ?_
    rw [binary_inverse_left hX']
    simp
  have t2 : expressible_by_small_circuit_val (n * (5 * (h + w) + 3)) fun y => of_submodule (∀ i : Fin n,
      fin_function_fin_equiv_combinatorics (fun a => L y i.castSucc (.inl a)) * 2 ^ w + fin_function_fin_equiv_combinatorics (fun a => L y i.castSucc (.inr a)) <
        fin_function_fin_equiv_combinatorics (fun a => L y i.succ (.inl a)) * 2 ^ w + fin_function_fin_equiv_combinatorics (fun a => L y i.succ (.inr a))) := by
    have := universal_quantifier_measure_bound (J := Fin n) fun i => expressible_by_small_circuit.concatenated_vector_comparison_circuit_complexity_encoding_3 (a := fun y a => L y i.castSucc (.inl a))
      (b := fun y a => L y i.succ (.inl a)) (a' := fun y a => L y i.castSucc (.inr a))
      (b' := fun y a => L y i.succ (.inr a)) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _)
    rwa [Fintype.card_fin] at this
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := tag_value_consistency_decidable_in_bounded_steps (ι ⊕ B) (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
    (fun y => Sum.elim (p (evaluated_family_in_kernel y)) fun i : Fin (n + 1) => inv_fun_decode w i)
    (fun y => Sum.elim (fun z => Sum.elim (k (evaluated_family_in_kernel y) z) (inv_fun_decode w (e z))) (L y))
    (by simp only [Fintype.card_sum, Fintype.card_fin, hn, pow_succ]; omega)
    (by rintro (z | i) j; exacts [lp z j, lc _])
    (by rintro (z | i) (j | j); exacts [valuation_extension_property_via_adjoin z j, lc _, lL i _, lL i _])
  have hso : ∀ x : ι → F, ∃ q : X ≃ Fin (n + 1), StrictMono fun i => fin_function_fin_equiv_combinatorics (k x (q.symm i)) * 2 ^ w + e (q.symm i) :=
    fun x => injective_induces_strictly_monotone_bijection (mixed_radix_injective (k := fun z => fin_function_fin_equiv_combinatorics (k x z)) he hw) hn
  have cartan_element_bracket_action := sum_elimination_measure (conjunction_measure_additive t1 (conjunction_measure_additive t2 bound_on_bind_one_pow_lie_lattice_entry_bounds))
    (fun x b => Sum.elim (k x ((hso x).choose.symm b.1)) (inv_fun_decode w (e ((hso x).choose.symm b.1))) b.2)
    (q := fun x => ∀ z, fin_function_fin_equiv_combinatorics (p x z) = u0_lower_bound (fun z => fin_function_fin_equiv_combinatorics (k x z) * 2 ^ w + e z) z) fun x b => by
      refine (unique_encoding_characterization hn hX' he hw (k x) (p x) (fun i c => b (i, c)) _ (hso x).choose_spec).trans
        (and_congr_left' ⟨fun hb => funext fun ⟨i, c⟩ => congrFun (congrFun hb i) c, ?_⟩)
      rintro rfl
      rfl
  refine degree_monotone_circuit_complexity_encoding cartan_element_bracket_action ?_
  simp only [B, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hn]
  have h4 : 4 ≤ (w + 2) ^ 2 := by nlinarith
  nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w), Nat.zero_le ((n + 1) * (h + 2 * w + 1))]

lemma pairing_involution_existence (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, u0_lower_bound (fun z => k z.1 * W + e z) x / 2 = u0_lower_bound (fun z => k z.1 * W + e z) y / 2 ∧
      u0_lower_bound (fun z => k z.1 * W + e z) x % 2 ≠ u0_lower_bound (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  set key : J × Bool → ℕ := fun z => k z.1 * W + e z with v_le_bound_expr
  obtain ⟨q, hq⟩ := injective_induces_strictly_monotone_bijection (mixed_radix_injective (k := fun z => k z.1) he hW) rfl
  have hP : ∀ x, u0_lower_bound key x = q x := rank_via_strictly_monotone_bijection q hq
  have hlt : ∀ x y, key x < key y ↔ q x < q y := fun x y => by
    simpa using hq.lt_iff_lt (a := q x) (b := q y)
  have h_left_kernel_3 : ∀ x y, key x < key y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y :=
    fun x y => mixed_radix_comparison_combinatorial_witness_bounds (hW x) (hW y)
  have hqm : ∀ x, (q x : ℕ) < 2 * card J := fun x => by
    have := (q x).isLt; simpa [Fintype.card_prod, mul_comm] using this
  let pt : J × Bool → Fin (card (J × Bool)) := fun x =>
    ⟨if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1, by
      have := hqm x; simp only [Fintype.card_prod, Fintype.card_bool]; split_ifs <;> omega⟩
  let σ := fun x => q.symm (pt x)
  have hσ : ∀ x, (q (σ x) : ℕ) = if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1 := fun x => by
    simp [σ, pt]
  have hnb : ∀ u v, (q v : ℕ) = (q u : ℕ) + 1 → (q u : ℕ) % 2 = 0 → k v.1 = k u.1 := by
    intro u v huv homogeneous_form_eval_diophantine_approximation_main_2
    by_contra kernel_nonzero_2
    have h_ku_lt_kv : k u.1 < k v.1 := by
      have := (h_left_kernel_3 u v).1 ((hlt u v).2 (by rw [Fin.lt_def]; omega))
      omega
    have h_set_eq_singleton : (univ.filter fun z => key z < key v) =
        (univ.filter fun j => k j < k v.1 : Finset J) ×ˢ (univ : Finset Bool) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
      constructor
      · intro hz
        have hzu : (q z : ℕ) ≤ q u := by have := (hlt z v).1 hz; rw [Fin.lt_def] at this; omega
        rcases hzu.lt_or_eq with h | h
        · have := (h_left_kernel_3 z u).1 ((hlt z u).2 (Fin.lt_def.2 h)); omega
        · rw [q.injective (Fin.ext h)]; exact h_ku_lt_kv
      · intro hz; exact (h_left_kernel_3 z v).2 (Or.inl hz)
    have hpos : (q v : ℕ) = 2 * #{j | k j < k v.1} := by
      rw [← hP v]; unfold u0_lower_bound; rw [h_set_eq_singleton, card_product, card_univ, Fintype.card_bool, mul_comm]
    omega
  have h_card_bound_25 : ∀ x, k (σ x).1 = k x.1 := by
    intro x
    have h := hσ x
    split_ifs at h with hx
    · exact hnb x (σ x) h hx
    · exact (hnb (σ x) x (by omega) (by omega)).symm
  have hlast : ∀ i, (σ (i, false)).2 = true → ∀ j, k j = k i → (q (j, false) : ℕ) ≤ q (i, false) := by
    intro i hi j hj
    obtain ⟨v, boolean_component_weight⟩ : ∃ v, v = σ (i, false) := ⟨_, rfl⟩
    rw [← boolean_component_weight] at hi
    have hkv : k v.1 = k i := by rw [boolean_component_weight]; exact h_card_bound_25 _
    have hvt : v = (v.1, true) := Prod.ext rfl hi
    have hbv : ∀ j, e (j, false) < e v := fun j => by rw [hvt]; exact hb j v.1
    have bound_monotone_exponent : (q v : ℕ) = (q (i, false) : ℕ) + 1 := by
      have h := hσ (i, false)
      rw [← boolean_component_weight] at h
      split_ifs at h with hx
      · exact h
      · exfalso
        have h' := (h_left_kernel_3 v (i, false)).1 ((hlt _ _).2 (by rw [Fin.lt_def]; omega))
        have := hbv i
        dsimp only at h'
        omega
    by_contra hgt
    rcases (show (q v : ℕ) ≤ q (j, false) by omega).lt_or_eq with h | h
    · have h' := (h_left_kernel_3 v (j, false)).1 ((hlt _ _).2 (Fin.lt_def.2 h))
      have := hbv j
      dsimp only at h'
      omega
    · have := q.injective (Fin.ext h); rw [hvt] at this; simp at this
  refine ⟨σ, fun x y => ?_, h_card_bound_25, fun i j hij hi hj => ?_⟩
  · rw [hP, hP]
    constructor
    · intro hxy
      apply q.injective; apply Fin.ext; rw [hσ]; split_ifs <;> omega
    · rintro rfl; rw [hσ]; split_ifs <;> omega
  · have := q.injective (Fin.ext (le_antisymm (hlast i hi j hij.symm) (hlast j hj i hij)))
    simpa using this.symm

end
end entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function
