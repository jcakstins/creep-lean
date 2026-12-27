module

public import Part2.TwoBar

/-!
# Any number of bars that share one strain

The two-bar structure with any finite number of bars: a surface layer whose properties vary
with depth, cut into slices, is the case in mind. All bars have the same total strain and
together they carry a fixed load. Each has its own modulus, its own creep law and its own
mismatch strain at the start of the dwell.

With more than two bars the stresses need not move one way: a bar in the middle can gain
stress and then lose it. What survives is the bound on creep strain. Measure each bar's start
by its *elastic over-strain*, the amount by which its stress exceeds its steady-state stress,
divided by its modulus. Then the creep strain of every bar stays within the spread of the
start over-strains of the steady-state line, at every instant (`M1`). For two bars the spread
is the redistribution allowance of statement `S2`.

| Part | Content |
|---|---|
| M | many bars: creep strain, total strain and stress stay within the spread of the start |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

open Part1

namespace Part2

/-- **A finite family whose largest member cannot rise.** Let `h i` be finitely many functions,
continuous on `[a, b]` with right derivatives on `[a, b)`. If, at every instant, each member
that is the largest of the family and lies above `M` has a non-positive right derivative, and
every member starts at or below `M`, then every member stays at or below `M`. -/
theorem family_le_of_max_nonincreasing {ι : Type*} [Finite ι] {h h' : ι → ℝ → ℝ} {a b M : ℝ}
    (hc : ∀ i, ContinuousOn (h i) (Icc a b))
    (hd : ∀ i, ∀ t ∈ Ico a b, HasDerivWithinAt (h i) (h' i t) (Ici t) t)
    (h0 : ∀ i, h i a ≤ M)
    (hmax : ∀ t ∈ Ico a b, ∀ i, (∀ j, h j t ≤ h i t) → M < h i t → h' i t ≤ 0) :
    ∀ i, ∀ t ∈ Icc a b, h i t ≤ M := by
  -- For every δ > 0 the family stays below the rising fence `M + δ·(1 + (t - a))`.
  have key : ∀ δ > 0, ∀ t ∈ Icc a b, ∀ i, h i t ≤ M + δ * (1 + (t - a)) := by
    intro δ hδ
    set B : ℝ → ℝ := fun t => M + δ * (1 + (t - a)) with hB
    have hBc : Continuous B := by rw [hB]; fun_prop
    have hBd : ∀ t, HasDerivAt B δ t := by
      intro t
      rw [hB]
      simpa using (((hasDerivAt_id t).sub_const a).const_add 1 |>.const_mul δ).const_add M
    set s : Set ℝ := {t | ∀ i, h i t ≤ B t} with hs
    have hclosed : IsClosed (s ∩ Icc a b) := by
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
      · have : s = univ := by
          ext t
          simp [hs]
        rw [this, univ_inter]
        exact isClosed_Icc
      · have : s ∩ Icc a b = ⋂ i, {t | t ∈ Icc a b ∧ h i t ≤ B t} := by
          ext t
          simp only [hs, mem_inter_iff, mem_ofPred_eq, mem_iInter]
          exact ⟨fun ⟨h1, h2⟩ i => ⟨h2, h1 i⟩, fun h1 => ⟨fun j => (h1 j).2, (h1 i₀).1⟩⟩
        rw [this]
        exact isClosed_iInter fun i => isClosed_Icc.isClosed_le (hc i) hBc.continuousOn
    have hstart : a ∈ s := by
      intro i
      have : B a = M + δ := by simp [hB]
      linarith [h0 i]
    have hsub : Icc a b ⊆ s := by
      refine hclosed.Icc_subset_of_forall_exists_gt hstart ?_
      rintro x ⟨hxs, hx⟩ y hy
      -- every member is below the fence just after `x`
      have hev : ∀ i, ∀ᶠ z in 𝓝[>] x, h i z < B z := by
        intro i
        rcases (hxs i).lt_or_eq with hlt | heq
        · have hsubset : Ioc x b ⊆ Icc a b := fun z hz => ⟨hx.1.trans hz.1.le, hz.2⟩
          have hcont : ContinuousWithinAt (fun z => B z - h i z) (Ioc x b) x :=
            ((hBc.continuousOn.sub (hc i)) x ⟨hx.1, hx.2.le⟩).mono hsubset
          have hpos : 0 < B x - h i x := by linarith
          have h2 := hcont.eventually (Ioi_mem_nhds hpos)
          rw [nhdsWithin_Ioc_eq_nhdsGT hx.2] at h2
          exact h2.mono fun z hz => by
            have : 0 < B z - h i z := hz
            linarith
        · have hbig : ∀ j, h j x ≤ h i x := fun j => heq ▸ hxs j
          have hgt : M < h i x := by
            rw [heq]
            have : 0 < δ * (1 + (x - a)) := mul_pos hδ (by linarith [hx.1])
            simp only [hB]
            linarith
          have hle := hmax x hx i hbig hgt
          have hder : HasDerivWithinAt (fun z => B z - h i z) (δ - h' i x) (Ioi x) x :=
            ((hBd x).hasDerivWithinAt.sub (hd i x hx)).Ioi_of_Ici
          have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hder
          have hpos : 0 < δ - h' i x := by linarith
          have h1 := hslope.eventually (Ioi_mem_nhds hpos)
          filter_upwards [h1, self_mem_nhdsWithin] with z hz hzx
          rw [slope_def_field] at hz
          have hzx' : 0 < z - x := sub_pos.2 hzx
          have := (div_pos_iff_of_pos_right hzx').1 hz
          simp only [heq, sub_self, sub_zero] at this
          linarith
      have hall : ∀ᶠ z in 𝓝[>] x, ∀ i, h i z < B z := eventually_all.2 hev
      have hIoc : Ioc x y ∈ 𝓝[>] x := Ioc_mem_nhdsGT hy
      obtain ⟨z, hz, hzI⟩ := (hall.and hIoc).exists
      exact ⟨z, fun i => (hz i).le, hzI⟩
    intro t ht i
    exact hsub ht i
  intro i t ht
  have hc1 : 0 < 1 + (t - a) := by linarith [ht.1]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have := key (η / (1 + (t - a))) (div_pos hη hc1) t ht i
  rwa [div_mul_cancel₀ η hc1.ne'] at this

/-! ## The structure -/

/-- **Bars in parallel under a fixed load.** Each bar `i` has modulus `E i`, share `φ i` of the
cross-section and creep law `f i`. `σ i` and `c i` are its stress and its creep strain
accumulated in the dwell, and `ε` is the total strain, the same for every bar.

* `equil`  : the load is shared. `P` is the mean stress when the shares add to one.
* `compat` : every bar has the total strain `ε`. The *mismatch strain* `m i` is what the bar
  carries besides elastic and creep strain at the start of the dwell: plastic strain from
  loading, thermal expansion. Only differences of the `m i` matter.
* `creep`  : each bar creeps at the rate its own law gives at its own stress. -/
structure IsBars {ι : Type*} [Fintype ι] (E φ : ι → ℝ) (f : ι → ℝ → ℝ) (P : ℝ) (m : ι → ℝ)
    (T : ℝ) (ε : ℝ → ℝ) (σ c : ι → ℝ → ℝ) : Prop where
  equil : ∀ t ∈ Icc 0 T, ∑ i, φ i * σ i t = P
  compat : ∀ i, ∀ t ∈ Icc 0 T, σ i t / E i + c i t + m i = ε t
  init : ∀ i, c i 0 = 0
  cont : ∀ i, ContinuousOn (c i) (Icc 0 T)
  creep : ∀ i, ∀ t ∈ Ico 0 T, HasDerivWithinAt (c i) (f i (σ i t)) (Ici t) t

/-- **Elastic over-strain of bar `i` at the start of the dwell**: the amount by which its
start stress exceeds the stress `s i`, divided by its modulus. -/
noncomputable def overStrain {ι : Type*} (E s : ι → ℝ) (σ : ι → ℝ → ℝ) (i : ι) : ℝ :=
  (σ i 0 - s i) / E i

section
variable {ι : Type*} [Fintype ι] {E φ s m : ι → ℝ} {f : ι → ℝ → ℝ} {P T r lo hi : ℝ}
  {ε : ℝ → ℝ} {σ c : ι → ℝ → ℝ}

/-- The elastic over-strain of a bar at a later instant: its start value, less its creep
strain beyond the steady-state line, plus the total strain beyond that line. -/
theorem IsBars.overStrain_eq (h : IsBars E φ f P m T ε σ c) (i : ι) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    (σ i t - s i) / E i =
      overStrain E s σ i - (c i t - r * t) + (ε t - ε 0 - r * t) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have e1 := h.compat i t ht
  have e0 := h.compat i 0 h0
  rw [h.init i] at e0
  unfold overStrain
  rw [sub_div, sub_div]
  linarith

/-- Under the same load, some bar is at or above its steady-state stress. -/
theorem IsBars.exists_ge [Nonempty ι] (hφ : ∀ i, 0 < φ i) (hs : ∑ i, φ i * s i = P)
    (h : IsBars E φ f P m T ε σ c) {t : ℝ} (ht : t ∈ Icc 0 T) : ∃ j, s j ≤ σ j t := by
  by_contra hcon
  push Not at hcon
  have hlt : ∑ i, φ i * σ i t < ∑ i, φ i * s i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun j _ => mul_lt_mul_of_pos_left (hcon j) (hφ j)
  rw [h.equil t ht, hs] at hlt
  exact lt_irrefl _ hlt

/-- Under the same load, some bar is at or below its steady-state stress. -/
theorem IsBars.exists_le [Nonempty ι] (hφ : ∀ i, 0 < φ i) (hs : ∑ i, φ i * s i = P)
    (h : IsBars E φ f P m T ε σ c) {t : ℝ} (ht : t ∈ Icc 0 T) : ∃ j, σ j t ≤ s j := by
  by_contra hcon
  push Not at hcon
  have hlt : ∑ i, φ i * s i < ∑ i, φ i * σ i t :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun j _ => mul_lt_mul_of_pos_left (hcon j) (hφ j)
  rw [h.equil t ht, hs] at hlt
  exact lt_irrefl _ hlt

/-! ## Part M — many bars -/

/-- **M1 (creep strain stays within the spread of the start over-strains).** Let `s` be the
steady state for the load: the stresses `s i` share the load and every bar creeps at the one
rate `r` there. Let the elastic over-strains at the start, `(σᵢ(0) − sᵢ)/Eᵢ`, all lie between
`lo` and `hi`. Then for every bar and at every instant

    (σᵢ(0) − sᵢ)/Eᵢ − hi ≤ cᵢ(t) − r·t ≤ (σᵢ(0) − sᵢ)/Eᵢ − lo.

The creep strain of each bar is within `hi − lo` of the steady-state line, whatever the
number of bars, whatever the creep laws (non-decreasing in stress) and however far the
redistribution has gone. For two bars `hi − lo` is the allowance of statement `S2`. -/
theorem bars_creepStrain_bounds [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P) (hr : ∀ i, f i (s i) = r)
    (hlo : ∀ j, lo ≤ overStrain E s σ j) (hhi : ∀ j, overStrain E s σ j ≤ hi)
    (h : IsBars E φ f P m T ε σ c) :
    ∀ i, ∀ t ∈ Icc 0 T,
      overStrain E s σ i - hi ≤ c i t - r * t ∧ c i t - r * t ≤ overStrain E s σ i - lo := by
  -- `H i t` is the over-strain of bar `i` less the total strain beyond the steady-state line.
  set H : ι → ℝ → ℝ := fun i t => overStrain E s σ i - c i t + r * t with hH
  have hHc : ∀ i, ContinuousOn (H i) (Icc 0 T) := fun i =>
    (continuousOn_const.sub (h.cont i)).add (by fun_prop)
  have hHd : ∀ i, ∀ t ∈ Ico 0 T, HasDerivWithinAt (H i) (r - f i (σ i t)) (Ici t) t := by
    intro i t ht
    have h1 := ((h.creep i t ht).const_sub (overStrain E s σ i)).add
      (((hasDerivAt_id' t).const_mul r).hasDerivWithinAt (s := Ici t))
    have h2 : HasDerivWithinAt (H i) (-f i (σ i t) + r * 1) (Ici t) t := h1
    convert h2 using 1
    ring
  -- the ordering of the `H i` at an instant is the ordering of the over-strains then
  have hord : ∀ t ∈ Icc 0 T, ∀ i j,
      (σ i t - s i) / E i - (σ j t - s j) / E j = H i t - H j t := by
    intro t ht i j
    rw [h.overStrain_eq (s := s) (r := r) i ht, h.overStrain_eq (s := s) (r := r) j ht]
    simp only [hH]
    ring
  have hupper : ∀ i, ∀ t ∈ Icc 0 T, H i t ≤ hi := by
    refine family_le_of_max_nonincreasing hHc hHd (fun i => ?_) ?_
    · simp only [hH, h.init i]
      linarith [hhi i]
    · intro t ht i hbig _
      have htI : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      obtain ⟨j, hj⟩ := h.exists_ge hφ hs htI
      have hjq : 0 ≤ (σ j t - s j) / E j := div_nonneg (sub_nonneg.2 hj) (hE j).le
      have hiq : 0 ≤ (σ i t - s i) / E i := by linarith [hord t htI i j, hbig j]
      have hsi : s i ≤ σ i t := by
        have := (le_div_iff₀ (hE i)).1 hiq
        rw [zero_mul] at this
        linarith
      linarith [hf i hsi, hr i]
  have hlower : ∀ i, ∀ t ∈ Icc 0 T, -H i t ≤ -lo := by
    refine family_le_of_max_nonincreasing (h := fun i t => -H i t)
      (h' := fun i t => -(r - f i (σ i t))) (fun i => (hHc i).neg)
      (fun i t ht => (hHd i t ht).neg) (fun i => ?_) ?_
    · simp only [hH, h.init i]
      linarith [hlo i]
    · intro t ht i hbig _
      have htI : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      obtain ⟨j, hj⟩ := h.exists_le hφ hs htI
      have hjq : (σ j t - s j) / E j ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hj) (hE j).le
      have hiq : (σ i t - s i) / E i ≤ 0 := by linarith [hord t htI i j, hbig j]
      have hsi : σ i t ≤ s i := by
        have := (div_le_iff₀ (hE i)).1 hiq
        rw [zero_mul] at this
        linarith
      linarith [hf i hsi, hr i]
  intro i t ht
  have h1 := hupper i t ht
  have h2 := hlower i t ht
  simp only [hH] at h1 h2
  constructor <;> linarith

/-- **M2 (total strain).** Under the conditions of `M1` the total strain, which is what a creep
test on the whole section records, stays between `−hi` and `−lo` of the steady-state line:

    −hi ≤ ε(t) − ε(0) − r·t ≤ −lo.

It never lags the line by more than the largest start over-strain and never leads it by more
than the largest start under-strain. -/
theorem bars_totalStrain_bounds [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P) (hr : ∀ i, f i (s i) = r)
    (hlo : ∀ j, lo ≤ overStrain E s σ j) (hhi : ∀ j, overStrain E s σ j ≤ hi)
    (h : IsBars E φ f P m T ε σ c) :
    ∀ t ∈ Icc 0 T, -hi ≤ ε t - ε 0 - r * t ∧ ε t - ε 0 - r * t ≤ -lo := by
  intro t ht
  have hb := bars_creepStrain_bounds hE hφ hf hs hr hlo hhi h
  constructor
  · obtain ⟨j, hj⟩ := h.exists_ge hφ hs ht
    have hjq : 0 ≤ (σ j t - s j) / E j := div_nonneg (sub_nonneg.2 hj) (hE j).le
    rw [h.overStrain_eq (s := s) (r := r) j ht] at hjq
    linarith [(hb j t ht).1]
  · obtain ⟨j, hj⟩ := h.exists_le hφ hs ht
    have hjq : (σ j t - s j) / E j ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hj) (hE j).le
    rw [h.overStrain_eq (s := s) (r := r) j ht] at hjq
    linarith [(hb j t ht).2]

/-- **M3 (stress).** Under the conditions of `M1` the stress of every bar stays within
`Eᵢ·(hi − lo)` of its steady-state stress, at every instant. With more than two bars a stress
need not move one way, but it cannot leave this band. -/
theorem bars_stress_bounds [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P) (hr : ∀ i, f i (s i) = r)
    (hlo : ∀ j, lo ≤ overStrain E s σ j) (hhi : ∀ j, overStrain E s σ j ≤ hi)
    (h : IsBars E φ f P m T ε σ c) :
    ∀ i, ∀ t ∈ Icc 0 T, |σ i t - s i| ≤ E i * (hi - lo) := by
  intro i t ht
  have hb := bars_creepStrain_bounds hE hφ hf hs hr hlo hhi h i t ht
  have ht' := bars_totalStrain_bounds hE hφ hf hs hr hlo hhi h t ht
  have hq := h.overStrain_eq (s := s) (r := r) i ht
  have h1 : (σ i t - s i) / E i ≤ hi - lo := by rw [hq]; linarith [hb.1, ht'.2]
  have h2 : -(hi - lo) ≤ (σ i t - s i) / E i := by rw [hq]; linarith [hb.2, ht'.1]
  rw [div_le_iff₀ (hE i)] at h1
  rw [le_div_iff₀ (hE i)] at h2
  rw [abs_le]
  constructor <;> nlinarith

end

/-- **M7 (a bar cut into slices).** Let the slices `j` be cut from the bars `π j`: each slice has
the modulus, the creep law and the mismatch strain of its bar, and the shares of the slices of a bar
add up to the share of the bar. Then the slices with the stresses of their bars are again bars in
parallel under the same load, the steady state carries the same load, and every slice has the start
over-strain of its bar. So the bounds `lo` and `hi` of `M1` do not change, however thin the slices
are. -/
theorem IsBars.slices {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {E φ s m : ι → ℝ}
    {f : ι → ℝ → ℝ} {P T : ℝ} {ε : ℝ → ℝ} {σ c : ι → ℝ → ℝ} (h : IsBars E φ f P m T ε σ c)
    (hs : ∑ i, φ i * s i = P) (π : κ → ι) {ψ : κ → ℝ} (hψ : ∀ i, ∑ j with π j = i, ψ j = φ i) :
    IsBars (fun j => E (π j)) ψ (fun j => f (π j)) P (fun j => m (π j)) T ε
        (fun j => σ (π j)) (fun j => c (π j)) ∧
      ∑ j, ψ j * s (π j) = P ∧
      ∀ j, overStrain (fun j => E (π j)) (fun j => s (π j)) (fun j => σ (π j)) j =
        overStrain E s σ (π j) := by
  have key : ∀ x : ι → ℝ, ∑ j, ψ j * x (π j) = ∑ i, φ i * x i := by
    intro x
    rw [← Finset.sum_fiberwise Finset.univ π]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hψ i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  exact ⟨
    { equil := fun t ht => (key fun i => σ i t).trans (h.equil t ht)
      compat := fun j => h.compat (π j)
      init := fun j => h.init (π j)
      cont := fun j => h.cont (π j)
      creep := fun j => h.creep (π j) }, (key s).trans hs, fun _ => rfl⟩

/-- **M8 (a stress that stays bounded as a slice is made thinner).** Let bars with shares that add
up to 1 carry a tensile load in proportion to weights `w j ≥ w₀ > 0`. The stress of bar `i`,
`P·wᵢ/Σⱼ φⱼ·wⱼ`, is at most `P·wᵢ/w₀`, whatever the shares. The weights are the creep strengths in
the steady state for Norton creep (`M4`), and the moduli after elastic loading. -/
theorem shared_stress_le {ι : Type*} [Fintype ι] {φ w : ι → ℝ} {P w₀ : ℝ} (hφ : ∀ i, 0 < φ i)
    (h1 : ∑ i, φ i = 1) (hw₀ : 0 < w₀) (hw : ∀ i, w₀ ≤ w i) (hP : 0 ≤ P) (i : ι) :
    P * w i / ∑ j, φ j * w j ≤ P * w i / w₀ := by
  have h2 : w₀ ≤ ∑ j, φ j * w j := by
    calc w₀ = ∑ j, φ j * w₀ := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ ∑ j, φ j * w j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (hφ j).le
  exact div_le_div_of_nonneg_left (mul_nonneg hP (hw₀.le.trans (hw i))) hw₀ h2

/-- **M4 (steady state for Norton creep in every bar).** With Norton creep `Aᵢ·σⁿ` in every
bar, a common exponent and a tensile load, the stresses

    sᵢ = P·κᵢ / Σⱼ φⱼ·κⱼ,      κᵢ = Aᵢ^(−1/n),

share the load and every bar creeps at the rate `(P / Σⱼ φⱼ·κⱼ)ⁿ` there. Compared with the
same section in one material with coefficient `A`, the creep rate is lower by the factor
`(Σⱼ φⱼ·(A/Aⱼ)^(1/n))ⁿ` when the shares add to one. -/
theorem nortonBars_steady {ι : Type*} [Fintype ι] [Nonempty ι] {φ A : ι → ℝ} {n P : ℝ}
    (hφ : ∀ i, 0 < φ i) (hA : ∀ i, 0 < A i) (hn : 0 < n) (hP : 0 ≤ P) :
    (∑ i, φ i * (P * A i ^ (-(1 / n)) / ∑ j, φ j * A j ^ (-(1 / n))) = P) ∧
      ∀ i, norton (A i) n (P * A i ^ (-(1 / n)) / ∑ j, φ j * A j ^ (-(1 / n))) =
        (P / ∑ j, φ j * A j ^ (-(1 / n))) ^ n := by
  set D := ∑ j, φ j * A j ^ (-(1 / n)) with hD
  have hκ : ∀ i, 0 < A i ^ (-(1 / n)) := fun i => Real.rpow_pos_of_pos (hA i) _
  have hDpos : 0 < D :=
    Finset.sum_pos (fun j _ => mul_pos (hφ j) (hκ j)) Finset.univ_nonempty
  constructor
  · have : ∀ i, φ i * (P * A i ^ (-(1 / n)) / D) = P / D * (φ i * A i ^ (-(1 / n))) := by
      intro i
      ring
    simp_rw [this, ← Finset.mul_sum]
    rw [← hD]
    field_simp
  · intro i
    have hs : 0 ≤ P * A i ^ (-(1 / n)) / D := div_nonneg (mul_nonneg hP (hκ i).le) hDpos.le
    have hPD : 0 ≤ P / D := div_nonneg hP hDpos.le
    have hsplit : P * A i ^ (-(1 / n)) / D = P / D * A i ^ (-(1 / n)) := by ring
    have hpow : (A i ^ (-(1 / n))) ^ n = (A i)⁻¹ := by
      rw [← Real.rpow_mul (hA i).le, neg_mul, one_div_mul_cancel hn.ne', Real.rpow_neg_one]
    rw [norton_of_nonneg hs, hsplit, Real.mul_rpow hPD (hκ i).le, hpow]
    field_simp [(hA i).ne']

/-- **M4a (the steady state is the only one).** Let every creep law be strictly increasing. Two sets
of stresses that carry the same load, each with one creep rate common to all bars, are the same. -/
theorem bars_steady_unique {ι : Type*} [Fintype ι] {φ s s' : ι → ℝ} {f : ι → ℝ → ℝ} {P r r' : ℝ}
    (hφ : ∀ i, 0 < φ i) (hf : ∀ i, StrictMono (f i))
    (hs : ∑ i, φ i * s i = P) (hr : ∀ i, f i (s i) = r)
    (hs' : ∑ i, φ i * s' i = P) (hr' : ∀ i, f i (s' i) = r') : s = s' := by
  have key : ∀ {a b : ι → ℝ} {p q : ℝ}, p ≤ q → ∑ i, φ i * a i = P → (∀ i, f i (a i) = p) →
      ∑ i, φ i * b i = P → (∀ i, f i (b i) = q) → a = b := by
    intro a b p q hpq ha hp hb hq
    have hle : ∀ i ∈ Finset.univ, φ i * a i ≤ φ i * b i := fun i _ =>
      mul_le_mul_of_nonneg_left ((hf i).le_iff_le.mp (by rw [hp, hq]; exact hpq)) (hφ i).le
    funext i
    exact mul_left_cancel₀ (hφ i).ne'
      ((Finset.sum_eq_sum_iff_of_le hle).mp (ha.trans hb.symm) i (Finset.mem_univ i))
  rcases le_total r r' with h | h
  · exact key h hs hr hs' hr'
  · exact (key h hs' hr' hs hr).symm

end Part2
