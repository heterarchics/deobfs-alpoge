import Proofs.derivation_approximation

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Submodule Set
variable {k K Ω σ τ ι : Type} [Field k] [Field K] [Field Ω] [Algebra k K]
theorem char_zero_extension (k K : Type) [Field k] [Field K] [Algebra k K] [CharZero k] : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
section
variable [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K]
theorem field_extension_finitely_generated.trans (a : field_extension_finitely_generated k Ω) (b : field_extension_finitely_generated Ω K) : field_extension_finitely_generated k K :=
  have := fg_top_iff.1 a
  have := fg_top_iff.1 b
  fg_top_iff.2 (.comp k Ω K)
variable (Ω) in
theorem field_extension_finitely_generated.top (a : field_extension_finitely_generated k K) : field_extension_finitely_generated Ω K :=
  have := fg_top_iff.1 a
  fg_top_iff.2 (.of_comp k Ω K)
theorem transcendence_basis_glue {t : τ → Ω} {y : σ → K} (a : IsTranscendenceBasis k t) (b : IsTranscendenceBasis Ω y) :
    IsTranscendenceBasis k (Sum.elim (algebraMap Ω K ∘ t) y) := by
  have := (a.sumElim_comp b).comp_equiv (Equiv.sumComm τ σ)
  convert this using 1
  ext (i | i) <;> rfl
theorem derivation_on_ideal_derivation_extension_algebraic.val_tendsto_inf {O : ValuationSubring K} (h : derivation_on_ideal_derivation_extension_algebraic Ω O) : derivation_on_ideal_derivation_extension_algebraic k O := ⟨h.1, fun c => IsScalarTower.algebraMap_apply k Ω K c ▸ h.2 _⟩
end
theorem field_extension_finitely_generated.fin (f : field_extension_finitely_generated k K) [Algebra.IsAlgebraic k K] : FiniteDimensional k K :=
  have := fg_top_iff.1 f
  Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem valuation_le_sup_weight [Fintype ι] (O : ValuationSubring K) (b : ι → K) (i : ι) : O.valuation (b i) ≤ value_group_of_family O b :=
  Finset.le_sup (f := fun i => O.valuation (b i)) (Finset.mem_univ i)
section
variable [Fintype ι] (b : ι → K) (O : ValuationSubring K)
theorem height_one_le_derivation_approximation_framework : 1 ≤ ht b O := le_max_left _ _
theorem height_pos_derivation_approximation_framework : 0 < ht b O := zero_lt_one.trans_le (height_one_le_derivation_approximation_framework b O)
theorem valuation_le_height (i : ι) : O.valuation (b i) ≤ ht b O := (valuation_le_sup_weight O b i).trans (le_max_right _ _)
variable {b O}
theorem ht_monotone_in_diameter {γ : O.ValueGroup} (h : 1 ≤ γ) (h' : ∀ i, O.valuation (b i) ≤ γ) : ht b O ≤ γ := max_le h (Finset.sup_le fun i _ => h' i)
theorem height_monotone_in_family [Fintype τ] {b' : τ → K} (h : range b ⊆ range b') : ht b O ≤ ht b' O := ht_monotone_in_diameter (height_one_le_derivation_approximation_framework _ _) fun i => by
  obtain ⟨j, e⟩ := h ⟨i, rfl⟩
  exact e ▸ valuation_le_height b' O j
variable (b O) in
theorem height_attained : ∃ β ∈ insert 1 (range b), β ≠ 0 ∧ O.valuation β = ht b O := by
  obtain ⟨β, m, h⟩ := exists_max_image (insert 1 (range b)) O.valuation ((finite_range b).insert 1) ⟨1, .inl rfl⟩
  have e : O.valuation β = ht b O := le_antisymm (by
    rcases m with rfl | ⟨i, rfl⟩
    exacts [(map_one _).trans_le (height_one_le_derivation_approximation_framework _ _), valuation_le_height b O i]) (ht_monotone_in_diameter ((map_one _).ge.trans (h 1 (.inl rfl))) fun i => h _ (.inr ⟨i, rfl⟩))
  exact ⟨β, m, O.valuation.pos_iff.1 (e ▸ height_pos_derivation_approximation_framework b O), e⟩
end
variable [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {O : ValuationSubring K} {m m' : ℕ} {g g' : K} {γ γ' : O.ValueGroup}
theorem tangent_space_structure.fin (h : tangent_space_structure z D) : FiniteDimensional (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  (field_extension_finitely_generated.top _ h.fg).fin
theorem tangent_space_structure.adjoin_separable [CharZero k] (h : tangent_space_structure z D) : Algebra.IsSeparable (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  have := char_zero_extension k (adjoin k (range z))
  inferInstance
theorem cone_small_valuation.pair_satisfies (a : cone_small_valuation D O m g γ) (b : cone_small_valuation D O m' g' γ') : ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (wronskian_det_derivation_valuation_bounds_6 D u) ^ m ∧
    O.valuation g' ≤ γ' * O.valuation (wronskian_det_derivation_valuation_bounds_6 D u) ^ m' := by
  obtain ⟨u, p, q⟩ := a
  obtain ⟨u', p', q'⟩ := b
  rcases le_total (O.valuation (wronskian_det_derivation_valuation_bounds_6 D u)) (O.valuation (wronskian_det_derivation_valuation_bounds_6 D u')) with l | l
  exacts [⟨u', p', q.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _)), q'⟩, ⟨u, p, q, q'.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _))⟩]
theorem cone_small_valuation.add (a : cone_small_valuation D O m g γ) (b : cone_small_valuation D O m g' γ) : cone_small_valuation D O m (g + g') γ :=
  (a.pair_satisfies b).imp fun _ h => ⟨h.1, O.valuation.map_add_le h.2.1 h.2.2⟩
theorem cone_small_valuation.mul (a : cone_small_valuation D O m g γ) (b : cone_small_valuation D O m' g' γ') : cone_small_valuation D O (m + m') (g * g') (γ * γ') :=
  (a.pair_satisfies b).imp fun _ h => ⟨h.1, by rw [map_mul, pow_add, mul_mul_mul_comm]; exact mul_le_mul' h.2.1 h.2.2⟩
theorem cone_small_valuation.mono (a : cone_small_valuation D O m g γ) (l : γ ≤ γ') : cone_small_valuation D O m g γ' := a.imp fun _ h => ⟨h.1, h.2.trans (mul_le_mul' l le_rfl)⟩
theorem pred_zero_iff : cone_small_valuation D O 0 g γ ↔ O.valuation g ≤ γ := ⟨fun ⟨_, _, h⟩ => by simpa using h, fun h => ⟨0, fun _ => O.zero_mem, by simpa using h⟩⟩
theorem cone_small_valuation.smul (a : cone_small_valuation D O m g γ) (l : O.valuation g' * γ ≤ γ') : cone_small_valuation D O m (g' * g) γ' := by
  simpa using ((pred_zero_iff.2 le_rfl).mul a).mono l
theorem cone_small_valuation.pow (a : cone_small_valuation D O m g γ) (n : ℕ) : cone_small_valuation D O (n * m) (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simpa using pred_zero_iff.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using h.mul a
theorem pred_finset_prod (s : Finset ι) {m : ι → ℕ} {g : ι → K} {γ : ι → O.ValueGroup} (h : ∀ i ∈ s, cone_small_valuation D O (m i) (g i) (γ i)) :
    cone_small_valuation D O (∑ i ∈ s, m i) (∏ i ∈ s, g i) (∏ i ∈ s, γ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using pred_zero_iff.2 (map_one _).le
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons]
    exact (h i (Finset.mem_cons_self _ _)).mul (ih fun j l => h j (Finset.mem_cons_of_mem l))
variable (D m γ) in
def pred_submodule (F : Type) [Field F] [Algebra F K] (o : Over F O) : Submodule F K where
  carrier := {g | cone_small_valuation D O m g γ}
  add_mem' := cone_small_valuation.add
  zero_mem' := ⟨0, fun _ => O.zero_mem, by simp⟩
  smul_mem' c g h := (Algebra.smul_def c g).symm ▸ cone_small_valuation.smul h (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c)))
section
variable {F : Type} [Field F] [Algebra F K] {o : Over F O} {U U' : Submodule F K}
theorem pred_submodule_mul (a : U ≤ pred_submodule D m γ F o) (b : U' ≤ pred_submodule D m' γ' F o) : U * U' ≤ pred_submodule D (m + m') (γ * γ') F o := mul_le.2 fun _ p _ q => cone_small_valuation.mul (a p) (b q)
theorem pred_submodule_pow (a : U ≤ pred_submodule D m γ F o) (n : ℕ) : U ^ n ≤ pred_submodule D (n * m) (γ ^ n) F o := by
  induction n with
  | zero => simpa using show (1 : K) ∈ pred_submodule D 0 1 F o from pred_zero_iff.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using pred_submodule_mul h a
end
variable (D m) in
def pred_intersection (w : ∀ O : ValuationSubring K, O.ValueGroup) : Submodule k K := ⨅ (O) (h : derivation_on_ideal_derivation_extension_algebraic k O), pred_submodule D m (w O) k h.2
theorem pred_intersection_iff {w : ∀ O : ValuationSubring K, O.ValueGroup} : g ∈ pred_intersection D m w ↔ full_diophantine_data D m w g := by
  simp only [pred_intersection, Submodule.mem_iInf]; rfl
section
variable {R L κ I : Type} [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Algebra k L] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Fintype I] [DecidableEq I]
  {t : τ → Ω} {y : κ → R} {j : I → R →ₐ[Ω] L} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω} {f : L}
variable (k t y j m c b) in
def pred_submodule_extension : Submodule k L := ⨅ (D) (_ : tangent_space_structure (k := k) (Z t y j) D), pred_intersection D m fun O => ht (algebraMap Ω L ∘ b) O ^ c
theorem pred_extension_iff : f ∈ pred_submodule_extension k m t y j c b ↔ good_function_structure_probabilistic_independence_bounds k t y j m c b f := by
  simp only [pred_submodule_extension, Submodule.mem_iInf, pred_intersection_iff]; rfl
theorem good_function_structure_probabilistic_independence_bounds.mono (h : good_function_structure_probabilistic_independence_bounds k t y j m c b f) (p : c ≤ c') (q : range b ⊆ range b') : good_function_structure_probabilistic_independence_bounds k t y j m c' b' f := fun D a O o =>
  (h D a O o).mono ((pow_le_pow_left' (height_monotone_in_family (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (height_one_le_derivation_approximation_framework _ _) p))
end
theorem tangent_space_structure.pair_def [CharZero k] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Fintype τ] [DecidableEq τ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : σ → K}
    {D' : τ ⊕ σ → Derivation k K K} (a : tangent_space_structure t D₀) (b : tangent_space_structure (Sum.elim (algebraMap Ω K ∘ t) y) D') (c : Ω) :
    (∀ i, D' (.inl i) (algebraMap Ω K c) = algebraMap Ω K (D₀ i c)) ∧ ∀ i, D' (.inr i) (algebraMap Ω K c) = 0 := by
  have := a.adjoin_separable
  have h := fun i => chain_property a.dual (IsScalarTower.toAlgHom k Ω K) (D' i) c
  have e : ∀ i j, D' i (algebraMap Ω K (t j)) = if i = .inl j then 1 else 0 := fun i j => b.dual i (.inl j)
  exact ⟨fun i => (h _).trans (by simp [e]), fun i => (h _).trans (by simp [e])⟩
theorem finite_index_family_fg [Finite ι] (x : ι → K) : (span_of_images k x).FG := fg_span (finite_range x)
theorem fg_of_derivation_expression [Finite ι] (d : σ → K → K) (x : ι → K) (θ : K) (a w : ℕ) : (multiplicative_submultiplicative k d x θ a w).FG :=
  ((fg_span_singleton _).mul ((finite_index_family_fg _).pow _)).mul ((finite_index_family_fg _).pow _)
end derivation_approximation_framework
