import Mathlib
set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.separating_model_data
open Set Pointwise

variable {G A : Type} [Group G] [MulAction G A]
section
variable (C S : Set A → Prop) (K : ℕ → Set A → Prop)
def nat_le_mul_class (W : Set A) : Prop := C W ∧ W.Nonempty ∧ ∀ Y Z, C Y → C Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def prod_pow_units (W : Set A) : Set ℕ := {m | ∃ c : Fin (m + 1) → Set A, StrictMono c ∧ ∀ i, nat_le_mul_class C (c i) ∧ c i ⊆ W}
def relation_monotone_zero_level (W : Set A) : ℤ := (sInf {m | ∃ Y, S Y ∧ W ⊆ Y ∧ sSup (prod_pow_units C Y) = m} : ℕ) - ((sSup (prod_pow_units C W) : ℕ) : ℤ)
def growth_bound_structure (V W : Set A) : Prop := nat_le_mul_class C W ∧ W ⊆ V ∧ ∀ W', nat_le_mul_class C W' → W ⊂ W' → W' ⊆ V → relation_monotone_zero_level C S W < relation_monotone_zero_level C S W'
def bounded_connected_decomposition (F : ℕ → ℕ) : Prop := ∀ V, C V → (∃ δ, K δ V) ∧ ∀ δ, K δ V → {W | growth_bound_structure C S V W}.Finite ∧ {W | growth_bound_structure C S V W}.ncard ≤ F δ ∧
  ∀ W, growth_bound_structure C S V W → ∃ Z, K (F δ) Z ∧ Maximal (fun Y => nat_le_mul_class C Y ∧ Y ⊆ Z) W
structure partition_data : Prop where
  derivation_vanishes_on_k0 : ∀ {δ V}, K δ V → C V
  matrix_map_K_to_C : ∀ {V}, C V → ∃ δ, K δ V
  km : ∀ {δ δ' V}, δ ≤ δ' → K δ V → K δ' V
end
def galois_span (Λ : Subgroup G) (W : Set A) : Set A := {y | ∃ γ ∈ Λ, ∃ y' ∈ W, y = γ • y'}
structure equivariance_data (Λ : Subgroup G) (T : Finset G) (j : ℕ) (C C' S S' : Set A → Prop) (K K' : ℕ → Set A → Prop) : Prop where
  c : partition_data C K
  c' : partition_data C' K'
  emp : C ∅
  un : ∀ Y Z, C Y → C Z → C (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, C Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  t : ∀ t ∈ T, t ∈ Λ
  fin : ∀ γ ∈ Λ, ∃ t ∈ T, ∀ Y, C Y → γ • Y = t • Y
  ceil_t_pow : ∀ {δ V}, K' δ V → K δ V
  inverse_mul_self_eq_one_conjugate_transpose_eigenvalue : ∀ {δ} {𝒱 : Set (Set A)}, 𝒱.Nonempty → (∀ V ∈ 𝒱, K δ V) → K δ (⋂₀ 𝒱)
  preserves_mem : ∀ {δ V}, K δ V → (∀ γ ∈ Λ, K δ (γ • V)) ∧ K' (j * δ) (galois_span Λ V)
  inv : ∀ {V}, C' V → galois_span Λ V ⊆ V
  sp : ∀ Y, S' Y ↔ ∃ Y₀, S Y₀ ∧ Y = galois_span Λ Y₀
  property_B_monotone_in_R : ∀ {Y}, S Y → C Y ∧ ∀ γ ∈ Λ, S (γ • Y)
variable {Λ : Subgroup G} {T : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop} {K K' : ℕ → Set A → Prop} {V W W' Y Z : Set A} {γ : G} {F F' : ℕ → ℕ}
theorem bounded_connected_decomposition.mono (c : partition_data C K) (h : bounded_connected_decomposition C S K F) (l : ∀ δ, F δ ≤ F' δ) : bounded_connected_decomposition C S K F' := fun V a => ⟨(h V a).1, fun δ b =>
  have := (h V a).2 δ b; ⟨this.1, this.2.1.trans (l δ), fun W o => (this.2.2 W o).imp fun _ z => ⟨c.km (l δ) z.1, z.2⟩⟩⟩
theorem subset_group_action_span : W ⊆ galois_span Λ W := fun x h => ⟨1, one_mem _, x, h, (one_smul _ _).symm⟩
theorem orbit_monotone_connected_decomposition_group_action (h : W ⊆ Y) : galois_span Λ W ⊆ galois_span Λ Y := fun _ ⟨γ, a, y, b, e⟩ => ⟨γ, a, y, h b, e⟩
theorem orbit_invariant (g : γ ∈ Λ) : galois_span Λ (γ • W) = galois_span Λ W := Subset.antisymm (by
  rintro _ ⟨μ, a, _, ⟨y, b, rfl⟩, rfl⟩; exact ⟨μ * γ, mul_mem a g, y, b, (mul_smul _ _ _).symm⟩) (by
  rintro _ ⟨μ, a, y, b, rfl⟩; exact ⟨μ * γ⁻¹, mul_mem a (inv_mem g), _, smul_mem_smul_set b, by simp [mul_smul]⟩)
theorem sub_smul_eq_map_diag {t : G} (e : galois_span Λ Y ⊆ Y) (u : t⁻¹ * γ ∈ Λ) : γ • Y = t • Y := by
  rw [← mul_inv_cancel_left t γ, mul_smul]
  exact congrArg _ (((subset_group_action_span.trans_eq (orbit_invariant u)).trans e).antisymm (subset_smul_set_iff.2 ((subset_group_action_span.trans_eq (orbit_invariant (inv_mem u))).trans e)))
namespace equivariance_data
variable (q : equivariance_data Λ T j C C' S S' K K')
include q
theorem action_preserves_C (g : γ ∈ Λ) (h : C Y) : C (γ • Y) := (q.c.matrix_map_K_to_C h).elim fun _ k => q.c.derivation_vanishes_on_k0 ((q.preserves_mem k).1 γ g)
theorem co (h : C Y) : C' (galois_span Λ Y) := (q.c.matrix_map_K_to_C h).elim fun _ k => q.c'.derivation_vanishes_on_k0 (q.preserves_mem k).2
theorem unit_conjugate (h : C' Y) : C Y := (q.c'.matrix_map_K_to_C h).elim fun _ k => q.c.derivation_vanishes_on_k0 (q.ceil_t_pow k)
theorem int_to_complex_vec (h : C Y) (k : C Z) : C (Y ∩ Z) := by
  obtain ⟨a, h⟩ := q.c.matrix_map_K_to_C h
  obtain ⟨b, k⟩ := q.c.matrix_map_K_to_C k
  rw [← sInter_pair]
  exact q.c.derivation_vanishes_on_k0 (q.inverse_mul_self_eq_one_conjugate_transpose_eigenvalue (δ := max a b) (insert_nonempty _ _) (by
    rintro _ (rfl | rfl); exacts [q.c.km (le_max_left a b) h, q.c.km (le_max_right a b) k]))
theorem ite_choice (w : nat_le_mul_class C W) (h : C Y) (l : W ⊆ galois_span Λ Y) : ∃ t ∈ T, W ⊆ t • Y := by
  classical
  have : ∀ s ⊆ T, C (⋃ t ∈ s, t • Y) ∧ (W ⊆ ⋃ t ∈ s, t • Y → ∃ t ∈ T, W ⊆ t • Y) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using ⟨q.emp, fun e => (w.2.1.ne_empty e).elim⟩
    | insert a s _ ih =>
      intro m
      rw [Finset.insert_subset_iff] at m
      rw [Finset.set_biUnion_insert]
      have c := q.action_preserves_C (q.t a m.1) h
      exact ⟨q.un _ _ c (ih m.2).1, fun l => (w.2.2 _ _ c (ih m.2).1 l).elim (fun l => ⟨a, m.1, l⟩) (ih m.2).2⟩
  refine (this T subset_rfl).2 (l.trans ?_)
  rintro _ ⟨γ, g, y, b, rfl⟩
  obtain ⟨t, m, e⟩ := q.fin γ g
  exact mem_biUnion m (e Y h ▸ smul_mem_smul_set b)
theorem lift_commute_and_matrix_identity (g : γ ∈ Λ) (h : C Y) (l : Y ⊆ γ • Y) : γ • Y ⊆ Y := by
  obtain ⟨_, ⟨μ, m, rfl⟩, k⟩ := q.wf ((· • Y) '' (Λ : Set G)) ⟨_, γ, g, rfl⟩ (by rintro _ ⟨μ, m, rfl⟩; exact q.action_preserves_C m h)
  have := k ⟨μ * γ⁻¹, mul_mem m (inv_mem g), mul_smul _ _ _⟩ (smul_set_mono (subset_smul_set_iff.1 l))
  exact smul_set_subset_iff_subset_inv_smul_set.2 (smul_set_subset_smul_set_iff.1 this)
theorem C_compact_preserved_under_action (g : γ ∈ Λ) (w : nat_le_mul_class C W) : nat_le_mul_class C (γ • W) := ⟨q.action_preserves_C g w.1, w.2.1.smul_set, fun Y Z a b l => by
  simp only [smul_set_subset_iff_subset_inv_smul_set, smul_set_union] at l ⊢
  exact w.2.2 _ _ (q.action_preserves_C (inv_mem g) a) (q.action_preserves_C (inv_mem g) b) l⟩
theorem sbo (w : nat_le_mul_class C W) : nat_le_mul_class C' (galois_span Λ W) := ⟨q.co w.1, w.2.1.mono subset_group_action_span, fun _ _ a b l =>
  (w.2.2 _ _ (q.unit_conjugate a) (q.unit_conjugate b) (subset_group_action_span.trans l)).imp (fun l => (orbit_monotone_connected_decomposition_group_action l).trans (q.inv a)) fun l => (orbit_monotone_connected_decomposition_group_action l).trans (q.inv b)⟩
theorem inj (w : nat_le_mul_class C W') (h : C W) (l : W ⊆ W') (o : galois_span Λ W' ⊆ galois_span Λ W) : W' ⊆ W :=
  (q.ite_choice w h (subset_group_action_span.trans o)).elim fun t k => k.2.trans (q.lift_commute_and_matrix_identity (q.t t k.1) h (l.trans k.2))
theorem lower_tail_sup (w : nat_le_mul_class C W') (h : C W) (l : W ⊂ W') : galois_span Λ W ⊂ galois_span Λ W' := ⟨orbit_monotone_connected_decomposition_group_action l.1, fun o => l.2 (q.inj w h l.1 o)⟩
theorem swap_sum_components (w : nat_le_mul_class C' W) : ∃ Y, nat_le_mul_class C Y ∧ galois_span Λ Y = W := by
  obtain ⟨Y, ⟨a, rfl⟩, m⟩ := q.wf {Y | C Y ∧ galois_span Λ Y = W} ⟨W, q.unit_conjugate w.1, (q.inv w.1).antisymm subset_group_action_span⟩ fun _ => And.left
  have k : ∀ Z, C Z → galois_span Λ Y ⊆ galois_span Λ (Y ∩ Z) → Y ⊆ Z := fun Z c l =>
    (m ⟨q.int_to_complex_vec a c, (orbit_monotone_connected_decomposition_group_action inter_subset_left).antisymm l⟩ inter_subset_left).trans inter_subset_right
  refine ⟨Y, ⟨a, w.2.1.elim fun _ ⟨_, _, y, b, _⟩ => ⟨y, b⟩, fun Z Z' c c' l =>
    (w.2.2 _ _ (q.co (q.int_to_complex_vec a c)) (q.co (q.int_to_complex_vec a c')) ?_).imp (k Z c) (k Z' c')⟩, rfl⟩
  exact fun _ ⟨γ, g, y, b, e⟩ => (l b).imp (fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩) fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩
theorem bounded_of_succ (w : nat_le_mul_class C' W) (h : C Y) (l : W ⊆ galois_span Λ Y) : ∃ y, nat_le_mul_class C y ∧ y ⊆ Y ∧ galois_span Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.swap_sum_components w
  obtain ⟨t, m, b⟩ := q.ite_choice a h (subset_group_action_span.trans l)
  exact ⟨_, q.C_compact_preserved_under_action (inv_mem (q.t t m)) a, subset_smul_set_iff.1 b, orbit_invariant (inv_mem (q.t t m))⟩
theorem wt_dot_g_diff (h : C Y) : prod_pow_units C' (galois_span Λ Y) = prod_pow_units C Y := by
  have : ∀ n (d : Fin n → Set A) Y, C Y → Monotone d → (∀ i, nat_le_mul_class C' (d i) ∧ d i ⊆ galois_span Λ Y) →
      ∃ c : Fin n → Set A, Monotone c ∧ ∀ i, (nat_le_mul_class C (c i) ∧ c i ⊆ Y) ∧ galois_span Λ (c i) = d i := fun n => by
    induction n with
    | zero => exact fun d _ _ m _ => ⟨d, m, fun i => i.elim0⟩
    | succ n ih =>
      intro d Y h m s
      obtain ⟨y, a, b, e⟩ := q.bounded_of_succ (s (.last n)).1 h (s _).2
      obtain ⟨c, c1, c2⟩ := ih (d ∘ Fin.castSucc) y a.1 (m.comp Fin.strictMono_castSucc.monotone) fun i => ⟨(s _).1, e ▸ m (Fin.le_last _)⟩
      refine ⟨Fin.snoc c y, fun i l k => ?_, fun i => ?_⟩
      · induction l using Fin.lastCases <;> induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [le_rfl, (c2 _).1.2, absurd k (Fin.castSucc_lt_last _).not_ge, c1 (Fin.castSucc_le_castSucc_iff.1 k)]
      · induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [⟨⟨a, b⟩, e⟩, ⟨⟨(c2 _).1.1, (c2 _).1.2.trans b⟩, (c2 _).2⟩]
  refine Subset.antisymm (fun m ⟨d, a, b⟩ => ?_) fun m ⟨c, a, b⟩ =>
    ⟨fun i => galois_span Λ (c i), fun i l k => q.lower_tail_sup (b l).1 (b i).1.1 (a k), fun i => ⟨q.sbo (b i).1, orbit_monotone_connected_decomposition_group_action (b i).2⟩⟩
  obtain ⟨c, c1, c2⟩ := this _ d Y h a.monotone b
  exact ⟨c, c1.strictMono_of_injective fun i l e => a.injective (by rw [← (c2 i).2, e, (c2 l).2]), fun i => (c2 i).1⟩
theorem codim_relative_least_subspace (w : nat_le_mul_class C W) : relation_monotone_zero_level C' S' (galois_span Λ W) = relation_monotone_zero_level C S W := by
  rw [relation_monotone_zero_level, relation_monotone_zero_level, q.wt_dot_g_diff w.1]
  congr 3
  refine Subset.antisymm ?_ fun m ⟨Y, a, b, e⟩ => ⟨_, (q.sp _).2 ⟨Y, a, rfl⟩, orbit_monotone_connected_decomposition_group_action b, by rwa [q.wt_dot_g_diff (q.property_B_monotone_in_R a).1]⟩
  rintro _ ⟨_, a', b, rfl⟩
  obtain ⟨Y, a, rfl⟩ := (q.sp _).1 a'
  obtain ⟨t, m, b⟩ := q.ite_choice w (q.property_B_monotone_in_R a).1 (subset_group_action_span.trans b)
  exact ⟨_, (q.property_B_monotone_in_R a).2 t (q.t t m), b, by rw [← q.wt_dot_g_diff (q.action_preserves_C (q.t t m) (q.property_B_monotone_in_R a).1), orbit_invariant (q.t t m)]⟩
theorem bound_composed (k : K δ V) {B : Finset G} (l : B ⊆ T) (n : B.Nonempty) : K δ (⋂₀ ((· • V) '' (B : Set G))) :=
  q.inverse_mul_self_eq_one_conjugate_transpose_eigenvalue (n.to_set.image _) (by rintro _ ⟨t, m, rfl⟩; exact (q.preserves_mem k).1 t (q.t t (l m)))
theorem mem_open_map_mul (k : K δ V) (w : nat_le_mul_class C W) (l : W ⊆ V) : ∃ B ⊆ T, B.Nonempty ∧ W ⊆ ⋂₀ ((· • V) '' (B : Set G)) ∧
    ∀ Y, nat_le_mul_class C' Y → galois_span Λ W ⊆ Y → Y ⊆ galois_span Λ (⋂₀ ((· • V) '' (B : Set G))) → ∃ y, nat_le_mul_class C y ∧ W ⊆ y ∧ y ⊆ V ∧ galois_span Λ y = Y := by
  classical
  have a : ∀ γ ∈ Λ, W ⊆ γ • V → γ • V ∈ (· • V) '' (T.filter (W ⊆ · • V) : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨m.1, m.2 V (q.c.derivation_vanishes_on_k0 k) ▸ l⟩), (m.2 V (q.c.derivation_vanishes_on_k0 k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have n : (T.filter (W ⊆ · • V)).Nonempty := o.imp fun _ => And.left
  have c := q.c.derivation_vanishes_on_k0 (q.bound_composed k (Finset.filter_subset _ _) n)
  refine ⟨_, Finset.filter_subset _ _, n, subset_sInter (by rintro _ ⟨t, m, rfl⟩; exact (Finset.mem_filter.1 m).2), fun Y s b d => ?_⟩
  obtain ⟨y, one_le_y_x, rfl⟩ := q.swap_sum_components s
  obtain ⟨t, m, e⟩ := q.ite_choice w one_le_y_x.1 (subset_group_action_span.trans b)
  obtain ⟨μ, m', e'⟩ := q.ite_choice (q.C_compact_preserved_under_action (q.t t m) one_le_y_x) c (subset_group_action_span.trans ((orbit_invariant (q.t t m)).trans_subset d))
  refine ⟨_, q.C_compact_preserved_under_action (q.t t m) one_le_y_x, e, e'.trans ((q.lift_commute_and_matrix_identity (q.t μ m') c (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _))), orbit_invariant (q.t t m)⟩
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u (Finset.mem_filter.1 z).1))
    (((e.trans e').trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm))
theorem up (delta_x_expansion_sum : 0 < j) (h : bounded_connected_decomposition C S K F) : bounded_connected_decomposition C' S' K' fun δ => j * F δ := fun V v => ⟨q.c'.matrix_map_K_to_C v, fun δ k => by
  obtain ⟨h1, h2, h3⟩ := (h V (q.unit_conjugate v)).2 δ (q.ceil_t_pow k)
  have l : {W | growth_bound_structure C' S' V W} ⊆ galois_span Λ '' {W | growth_bound_structure C S V W} := fun W o => by
    obtain ⟨y, a, rfl⟩ := q.swap_sum_components o.1
    exact ⟨y, ⟨a, subset_group_action_span.trans o.2.1, fun W' b c d => q.codim_relative_least_subspace a ▸ q.codim_relative_least_subspace b ▸ o.2.2 _ (q.sbo b) (q.lower_tail_sup b a.1 c) ((orbit_monotone_connected_decomposition_group_action d).trans (q.inv v))⟩, rfl⟩
  refine ⟨(h1.image _).subset l, (((ncard_le_ncard l (h1.image _)).trans (ncard_image_le h1)).trans h2).trans (Nat.le_mul_of_pos_left _ delta_x_expansion_sum),
    fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := l o
  obtain ⟨Z, z, m⟩ := h3 y a
  obtain ⟨B, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := q.mem_open_map_mul z a.1 m.1.2
  refine ⟨_, (q.preserves_mem (q.bound_composed z bound_iterated k_leq_R_bound)).2, ⟨o.1, orbit_monotone_connected_decomposition_group_action card_le_two_pow_T⟩, fun Y c d => ?_⟩
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, rfl⟩ := block_matrix_assembly Y c.1 d c.2
  exact orbit_monotone_connected_decomposition_group_action (m.2 ⟨u1, triple_product_of_t_minus_one_is_zero⟩ double_submodule_via_product)⟩
theorem teichmuller_downward (h : bounded_connected_decomposition C' S' K' F) : bounded_connected_decomposition C S K fun δ => 2 ^ T.card * (T.card * F (j * δ)) := fun V v => ⟨q.c.matrix_map_K_to_C v, fun δ k => by
  classical
  have H := fun B l n => have := (q.preserves_mem (q.bound_composed (B := B) k l n)).2; (h _ (q.c'.derivation_vanishes_on_k0 this)).2 _ this
  have a : ∀ W, growth_bound_structure C S V W → ∃ B ⊆ T, B.Nonempty ∧ growth_bound_structure C' S' (galois_span Λ (⋂₀ ((· • V) '' (B : Set G)))) (galois_span Λ W) := fun W o => by
    obtain ⟨B, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := q.mem_open_map_mul k o.1 o.2.1
    refine ⟨B, bound_iterated, k_leq_R_bound, q.sbo o.1, orbit_monotone_connected_decomposition_group_action card_le_two_pow_T, fun Y c d e => ?_⟩
    obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, rfl⟩ := block_matrix_assembly Y c d.1 e
    rw [q.codim_relative_least_subspace o.1, q.codim_relative_least_subspace u1]
    exact o.2.2 u u1 ⟨double_submodule_via_product, fun z => d.2 (orbit_monotone_connected_decomposition_group_action z)⟩ triple_product_of_t_minus_one_is_zero
  choose! f f1 f2 using fun W => q.swap_sum_components (W := W)
  choose! s hs using fun B l n => (H B l n).1.exists_finset_coe
  have l : {W | growth_bound_structure C S V W} ⊆ (T.powerset.filter (·.Nonempty)).biUnion fun B => T.image₂ (fun t W => t • f W) (s B) := fun W o => by
    obtain ⟨B, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := a W o
    obtain ⟨t, m, e⟩ := q.ite_choice o.1 (f1 _ card_le_two_pow_T.1).1 (subset_group_action_span.trans_eq (f2 _ card_le_two_pow_T.1).symm)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 bound_iterated, k_leq_R_bound⟩, Finset.mem_image₂.2 ⟨t, m, _,
      (hs B bound_iterated k_leq_R_bound).ge card_le_two_pow_T, (q.inj (q.C_compact_preserved_under_action (q.t t m) (f1 _ card_le_two_pow_T.1)) o.1.1 e ((orbit_invariant (q.t t m)).trans (f2 _ card_le_two_pow_T.1)).subset).antisymm e⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun B m =>
    (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq
      (Finset.card_powerset T)))), fun W o => ?_⟩
  · rw [Finset.mem_filter, Finset.mem_powerset] at m
    rw [← ncard_coe_finset, hs B m.1 m.2]
    exact (H B m.1 m.2).2.1
  obtain ⟨B, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := a W o
  obtain ⟨Z, z, m⟩ := (H B bound_iterated k_leq_R_bound).2.2 _ card_le_two_pow_T
  exact ⟨Z, q.c.km ((Nat.le_mul_of_pos_left _ (k_leq_R_bound.mono bound_iterated).card_pos).trans (Nat.le_mul_of_pos_left _ (by positivity))) (q.ceil_t_pow z),
    ⟨o.1, subset_group_action_span.trans m.1.2⟩, fun Y c d => q.inj c.1 o.1.1 d (m.2 ⟨q.sbo c.1, (orbit_monotone_connected_decomposition_group_action c.2).trans (q.inv (q.c'.derivation_vanishes_on_k0 z))⟩ (orbit_monotone_connected_decomposition_group_action d))⟩⟩
end equivariance_data

theorem index_type_constructor {H Γ Λ : Subgroup G} {T T' : Finset G} (h : ∀ γ ∈ H, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) (h' : ∀ γ ∈ H, ∃ t ∈ T', t⁻¹ * γ ∈ Λ) :
    ∃ (N : Subgroup G) (U : Finset G), N ≤ Γ ∧ N ≤ Λ ∧ (∀ γ ∈ H, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) ∧ U.card ≤ (T.card * T'.card).factorial ∧
      ∀ γ ∈ H, ∃ t ∈ U, t⁻¹ * γ ∈ N := by
  classical
  let P := (Γ ⊓ Λ).subgroupOf H
  choose! r r1 r2 using h
  choose! r' single_dot_prod det_map_eq using h'
  have i : Function.Injective fun x : H ⧸ P => ((⟨_, r1 _ x.out.2⟩, ⟨_, single_dot_prod _ x.out.2⟩) : T × T') := fun x y e => by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    rw [← x.out_eq', ← y.out_eq', QuotientGroup.eq]
    exact ⟨by simpa [e.1, mul_assoc] using mul_mem (inv_mem (r2 _ x.out.2)) (r2 _ y.out.2),
      by simpa [e.2, mul_assoc] using mul_mem (inv_mem (det_map_eq _ x.out.2)) (det_map_eq _ y.out.2)⟩
  have := Fintype.ofInjective _ i
  let φ := MulAction.toPermHom H (H ⧸ P)
  have l : φ.ker.map H.subtype ≤ Γ ⊓ Λ := Subgroup.map_le_iff_le_comap.2 (P.normalCore_eq_ker ▸ P.normalCore_le)
  refine ⟨_, Finset.univ.image fun σ => (Function.invFun φ σ).1, l.trans inf_le_left, l.trans inf_le_right, ?_, Finset.card_image_le.trans ?_,
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (φ ⟨γ, g⟩)), (Function.invFun φ (φ ⟨γ, g⟩))⁻¹ * ⟨γ, g⟩, ?_, rfl⟩⟩
  · rintro γ g _ ⟨β, b, rfl⟩
    exact ⟨_, φ.normal_ker.conj_mem β b ⟨γ, g⟩, rfl⟩
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.factorial_le (by simpa using Fintype.card_le_of_injective _ i)
  · show φ _ = 1
    rw [map_mul, map_inv, Function.invFun_eq (f := φ) ⟨_, rfl⟩, inv_mul_cancel]
end fast_growing_bounds_algebraic.B.separating_model_data
