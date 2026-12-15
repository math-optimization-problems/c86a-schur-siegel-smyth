module

public import Trace86.FmmUpperPanel
public import Trace86.Cert.U2Assembly
public import Trace86.Cert.PanelTop
public import Trace86.Cert.Panel00
public import Trace86.Cert.Panel01
public import Trace86.Cert.Panel02
public import Trace86.Cert.Panel03
public import Trace86.Cert.Panel04
public import Trace86.Cert.Panel05
public import Trace86.Cert.Panel06
public import Trace86.Cert.Panel07
public import Trace86.Cert.Panel08
public import Trace86.Cert.Panel09
public import Trace86.Cert.Panel10
public import Trace86.Cert.Panel11
public import Trace86.Cert.Panel12
public import Trace86.Cert.Panel13
public import Trace86.Cert.Panel14
public import Trace86.Cert.Panel15
public import Trace86.Cert.Panel16
public import Trace86.Cert.Panel17
public import Trace86.Cert.Panel18
public import Trace86.Cert.Panel19
public import Trace86.Cert.Panel20
public import Trace86.Cert.Panel21
public import Trace86.Cert.Panel22
public import Trace86.Cert.Panel23

@[expose] public section

open MeasureTheory Set Real AuxCore Trace86 Trace86.Fmm

namespace Trace86.Cert

def N_UP_PANELS : Nat := 256

def upPanelPath (i : Nat) : List Bool :=
  match Nat.ble 128 i with
  | true =>
      match Nat.ble 192 i with
      | true =>
          match Nat.ble 224 i with
          | true =>
              match Nat.ble 240 i with
              | true =>
                  match Nat.ble 248 i with
                  | true =>
                      match Nat.ble 252 i with
                      | true =>
                          match Nat.ble 254 i with
                          | true =>
                              match Nat.ble 255 i with
                              | true =>
                                  upPath_255
                              | false =>
                                  upPath_254
                          | false =>
                              match Nat.ble 253 i with
                              | true =>
                                  upPath_253
                              | false =>
                                  upPath_252
                      | false =>
                          match Nat.ble 250 i with
                          | true =>
                              match Nat.ble 251 i with
                              | true =>
                                  upPath_251
                              | false =>
                                  upPath_250
                          | false =>
                              match Nat.ble 249 i with
                              | true =>
                                  upPath_249
                              | false =>
                                  upPath_248
                  | false =>
                      match Nat.ble 244 i with
                      | true =>
                          match Nat.ble 246 i with
                          | true =>
                              match Nat.ble 247 i with
                              | true =>
                                  upPath_247
                              | false =>
                                  upPath_246
                          | false =>
                              match Nat.ble 245 i with
                              | true =>
                                  upPath_245
                              | false =>
                                  upPath_244
                      | false =>
                          match Nat.ble 242 i with
                          | true =>
                              match Nat.ble 243 i with
                              | true =>
                                  upPath_243
                              | false =>
                                  upPath_242
                          | false =>
                              match Nat.ble 241 i with
                              | true =>
                                  upPath_241
                              | false =>
                                  upPath_240
              | false =>
                  match Nat.ble 232 i with
                  | true =>
                      match Nat.ble 236 i with
                      | true =>
                          match Nat.ble 238 i with
                          | true =>
                              match Nat.ble 239 i with
                              | true =>
                                  upPath_239
                              | false =>
                                  upPath_238
                          | false =>
                              match Nat.ble 237 i with
                              | true =>
                                  upPath_237
                              | false =>
                                  upPath_236
                      | false =>
                          match Nat.ble 234 i with
                          | true =>
                              match Nat.ble 235 i with
                              | true =>
                                  upPath_235
                              | false =>
                                  upPath_234
                          | false =>
                              match Nat.ble 233 i with
                              | true =>
                                  upPath_233
                              | false =>
                                  upPath_232
                  | false =>
                      match Nat.ble 228 i with
                      | true =>
                          match Nat.ble 230 i with
                          | true =>
                              match Nat.ble 231 i with
                              | true =>
                                  upPath_231
                              | false =>
                                  upPath_230
                          | false =>
                              match Nat.ble 229 i with
                              | true =>
                                  upPath_229
                              | false =>
                                  upPath_228
                      | false =>
                          match Nat.ble 226 i with
                          | true =>
                              match Nat.ble 227 i with
                              | true =>
                                  upPath_227
                              | false =>
                                  upPath_226
                          | false =>
                              match Nat.ble 225 i with
                              | true =>
                                  upPath_225
                              | false =>
                                  upPath_224
          | false =>
              match Nat.ble 208 i with
              | true =>
                  match Nat.ble 216 i with
                  | true =>
                      match Nat.ble 220 i with
                      | true =>
                          match Nat.ble 222 i with
                          | true =>
                              match Nat.ble 223 i with
                              | true =>
                                  upPath_223
                              | false =>
                                  upPath_222
                          | false =>
                              match Nat.ble 221 i with
                              | true =>
                                  upPath_221
                              | false =>
                                  upPath_220
                      | false =>
                          match Nat.ble 218 i with
                          | true =>
                              match Nat.ble 219 i with
                              | true =>
                                  upPath_219
                              | false =>
                                  upPath_218
                          | false =>
                              match Nat.ble 217 i with
                              | true =>
                                  upPath_217
                              | false =>
                                  upPath_216
                  | false =>
                      match Nat.ble 212 i with
                      | true =>
                          match Nat.ble 214 i with
                          | true =>
                              match Nat.ble 215 i with
                              | true =>
                                  upPath_215
                              | false =>
                                  upPath_214
                          | false =>
                              match Nat.ble 213 i with
                              | true =>
                                  upPath_213
                              | false =>
                                  upPath_212
                      | false =>
                          match Nat.ble 210 i with
                          | true =>
                              match Nat.ble 211 i with
                              | true =>
                                  upPath_211
                              | false =>
                                  upPath_210
                          | false =>
                              match Nat.ble 209 i with
                              | true =>
                                  upPath_209
                              | false =>
                                  upPath_208
              | false =>
                  match Nat.ble 200 i with
                  | true =>
                      match Nat.ble 204 i with
                      | true =>
                          match Nat.ble 206 i with
                          | true =>
                              match Nat.ble 207 i with
                              | true =>
                                  upPath_207
                              | false =>
                                  upPath_206
                          | false =>
                              match Nat.ble 205 i with
                              | true =>
                                  upPath_205
                              | false =>
                                  upPath_204
                      | false =>
                          match Nat.ble 202 i with
                          | true =>
                              match Nat.ble 203 i with
                              | true =>
                                  upPath_203
                              | false =>
                                  upPath_202
                          | false =>
                              match Nat.ble 201 i with
                              | true =>
                                  upPath_201
                              | false =>
                                  upPath_200
                  | false =>
                      match Nat.ble 196 i with
                      | true =>
                          match Nat.ble 198 i with
                          | true =>
                              match Nat.ble 199 i with
                              | true =>
                                  upPath_199
                              | false =>
                                  upPath_198
                          | false =>
                              match Nat.ble 197 i with
                              | true =>
                                  upPath_197
                              | false =>
                                  upPath_196
                      | false =>
                          match Nat.ble 194 i with
                          | true =>
                              match Nat.ble 195 i with
                              | true =>
                                  upPath_195
                              | false =>
                                  upPath_194
                          | false =>
                              match Nat.ble 193 i with
                              | true =>
                                  upPath_193
                              | false =>
                                  upPath_192
      | false =>
          match Nat.ble 160 i with
          | true =>
              match Nat.ble 176 i with
              | true =>
                  match Nat.ble 184 i with
                  | true =>
                      match Nat.ble 188 i with
                      | true =>
                          match Nat.ble 190 i with
                          | true =>
                              match Nat.ble 191 i with
                              | true =>
                                  upPath_191
                              | false =>
                                  upPath_190
                          | false =>
                              match Nat.ble 189 i with
                              | true =>
                                  upPath_189
                              | false =>
                                  upPath_188
                      | false =>
                          match Nat.ble 186 i with
                          | true =>
                              match Nat.ble 187 i with
                              | true =>
                                  upPath_187
                              | false =>
                                  upPath_186
                          | false =>
                              match Nat.ble 185 i with
                              | true =>
                                  upPath_185
                              | false =>
                                  upPath_184
                  | false =>
                      match Nat.ble 180 i with
                      | true =>
                          match Nat.ble 182 i with
                          | true =>
                              match Nat.ble 183 i with
                              | true =>
                                  upPath_183
                              | false =>
                                  upPath_182
                          | false =>
                              match Nat.ble 181 i with
                              | true =>
                                  upPath_181
                              | false =>
                                  upPath_180
                      | false =>
                          match Nat.ble 178 i with
                          | true =>
                              match Nat.ble 179 i with
                              | true =>
                                  upPath_179
                              | false =>
                                  upPath_178
                          | false =>
                              match Nat.ble 177 i with
                              | true =>
                                  upPath_177
                              | false =>
                                  upPath_176
              | false =>
                  match Nat.ble 168 i with
                  | true =>
                      match Nat.ble 172 i with
                      | true =>
                          match Nat.ble 174 i with
                          | true =>
                              match Nat.ble 175 i with
                              | true =>
                                  upPath_175
                              | false =>
                                  upPath_174
                          | false =>
                              match Nat.ble 173 i with
                              | true =>
                                  upPath_173
                              | false =>
                                  upPath_172
                      | false =>
                          match Nat.ble 170 i with
                          | true =>
                              match Nat.ble 171 i with
                              | true =>
                                  upPath_171
                              | false =>
                                  upPath_170
                          | false =>
                              match Nat.ble 169 i with
                              | true =>
                                  upPath_169
                              | false =>
                                  upPath_168
                  | false =>
                      match Nat.ble 164 i with
                      | true =>
                          match Nat.ble 166 i with
                          | true =>
                              match Nat.ble 167 i with
                              | true =>
                                  upPath_167
                              | false =>
                                  upPath_166
                          | false =>
                              match Nat.ble 165 i with
                              | true =>
                                  upPath_165
                              | false =>
                                  upPath_164
                      | false =>
                          match Nat.ble 162 i with
                          | true =>
                              match Nat.ble 163 i with
                              | true =>
                                  upPath_163
                              | false =>
                                  upPath_162
                          | false =>
                              match Nat.ble 161 i with
                              | true =>
                                  upPath_161
                              | false =>
                                  upPath_160
          | false =>
              match Nat.ble 144 i with
              | true =>
                  match Nat.ble 152 i with
                  | true =>
                      match Nat.ble 156 i with
                      | true =>
                          match Nat.ble 158 i with
                          | true =>
                              match Nat.ble 159 i with
                              | true =>
                                  upPath_159
                              | false =>
                                  upPath_158
                          | false =>
                              match Nat.ble 157 i with
                              | true =>
                                  upPath_157
                              | false =>
                                  upPath_156
                      | false =>
                          match Nat.ble 154 i with
                          | true =>
                              match Nat.ble 155 i with
                              | true =>
                                  upPath_155
                              | false =>
                                  upPath_154
                          | false =>
                              match Nat.ble 153 i with
                              | true =>
                                  upPath_153
                              | false =>
                                  upPath_152
                  | false =>
                      match Nat.ble 148 i with
                      | true =>
                          match Nat.ble 150 i with
                          | true =>
                              match Nat.ble 151 i with
                              | true =>
                                  upPath_151
                              | false =>
                                  upPath_150
                          | false =>
                              match Nat.ble 149 i with
                              | true =>
                                  upPath_149
                              | false =>
                                  upPath_148
                      | false =>
                          match Nat.ble 146 i with
                          | true =>
                              match Nat.ble 147 i with
                              | true =>
                                  upPath_147
                              | false =>
                                  upPath_146
                          | false =>
                              match Nat.ble 145 i with
                              | true =>
                                  upPath_145
                              | false =>
                                  upPath_144
              | false =>
                  match Nat.ble 136 i with
                  | true =>
                      match Nat.ble 140 i with
                      | true =>
                          match Nat.ble 142 i with
                          | true =>
                              match Nat.ble 143 i with
                              | true =>
                                  upPath_143
                              | false =>
                                  upPath_142
                          | false =>
                              match Nat.ble 141 i with
                              | true =>
                                  upPath_141
                              | false =>
                                  upPath_140
                      | false =>
                          match Nat.ble 138 i with
                          | true =>
                              match Nat.ble 139 i with
                              | true =>
                                  upPath_139
                              | false =>
                                  upPath_138
                          | false =>
                              match Nat.ble 137 i with
                              | true =>
                                  upPath_137
                              | false =>
                                  upPath_136
                  | false =>
                      match Nat.ble 132 i with
                      | true =>
                          match Nat.ble 134 i with
                          | true =>
                              match Nat.ble 135 i with
                              | true =>
                                  upPath_135
                              | false =>
                                  upPath_134
                          | false =>
                              match Nat.ble 133 i with
                              | true =>
                                  upPath_133
                              | false =>
                                  upPath_132
                      | false =>
                          match Nat.ble 130 i with
                          | true =>
                              match Nat.ble 131 i with
                              | true =>
                                  upPath_131
                              | false =>
                                  upPath_130
                          | false =>
                              match Nat.ble 129 i with
                              | true =>
                                  upPath_129
                              | false =>
                                  upPath_128
  | false =>
      match Nat.ble 64 i with
      | true =>
          match Nat.ble 96 i with
          | true =>
              match Nat.ble 112 i with
              | true =>
                  match Nat.ble 120 i with
                  | true =>
                      match Nat.ble 124 i with
                      | true =>
                          match Nat.ble 126 i with
                          | true =>
                              match Nat.ble 127 i with
                              | true =>
                                  upPath_127
                              | false =>
                                  upPath_126
                          | false =>
                              match Nat.ble 125 i with
                              | true =>
                                  upPath_125
                              | false =>
                                  upPath_124
                      | false =>
                          match Nat.ble 122 i with
                          | true =>
                              match Nat.ble 123 i with
                              | true =>
                                  upPath_123
                              | false =>
                                  upPath_122
                          | false =>
                              match Nat.ble 121 i with
                              | true =>
                                  upPath_121
                              | false =>
                                  upPath_120
                  | false =>
                      match Nat.ble 116 i with
                      | true =>
                          match Nat.ble 118 i with
                          | true =>
                              match Nat.ble 119 i with
                              | true =>
                                  upPath_119
                              | false =>
                                  upPath_118
                          | false =>
                              match Nat.ble 117 i with
                              | true =>
                                  upPath_117
                              | false =>
                                  upPath_116
                      | false =>
                          match Nat.ble 114 i with
                          | true =>
                              match Nat.ble 115 i with
                              | true =>
                                  upPath_115
                              | false =>
                                  upPath_114
                          | false =>
                              match Nat.ble 113 i with
                              | true =>
                                  upPath_113
                              | false =>
                                  upPath_112
              | false =>
                  match Nat.ble 104 i with
                  | true =>
                      match Nat.ble 108 i with
                      | true =>
                          match Nat.ble 110 i with
                          | true =>
                              match Nat.ble 111 i with
                              | true =>
                                  upPath_111
                              | false =>
                                  upPath_110
                          | false =>
                              match Nat.ble 109 i with
                              | true =>
                                  upPath_109
                              | false =>
                                  upPath_108
                      | false =>
                          match Nat.ble 106 i with
                          | true =>
                              match Nat.ble 107 i with
                              | true =>
                                  upPath_107
                              | false =>
                                  upPath_106
                          | false =>
                              match Nat.ble 105 i with
                              | true =>
                                  upPath_105
                              | false =>
                                  upPath_104
                  | false =>
                      match Nat.ble 100 i with
                      | true =>
                          match Nat.ble 102 i with
                          | true =>
                              match Nat.ble 103 i with
                              | true =>
                                  upPath_103
                              | false =>
                                  upPath_102
                          | false =>
                              match Nat.ble 101 i with
                              | true =>
                                  upPath_101
                              | false =>
                                  upPath_100
                      | false =>
                          match Nat.ble 98 i with
                          | true =>
                              match Nat.ble 99 i with
                              | true =>
                                  upPath_099
                              | false =>
                                  upPath_098
                          | false =>
                              match Nat.ble 97 i with
                              | true =>
                                  upPath_097
                              | false =>
                                  upPath_096
          | false =>
              match Nat.ble 80 i with
              | true =>
                  match Nat.ble 88 i with
                  | true =>
                      match Nat.ble 92 i with
                      | true =>
                          match Nat.ble 94 i with
                          | true =>
                              match Nat.ble 95 i with
                              | true =>
                                  upPath_095
                              | false =>
                                  upPath_094
                          | false =>
                              match Nat.ble 93 i with
                              | true =>
                                  upPath_093
                              | false =>
                                  upPath_092
                      | false =>
                          match Nat.ble 90 i with
                          | true =>
                              match Nat.ble 91 i with
                              | true =>
                                  upPath_091
                              | false =>
                                  upPath_090
                          | false =>
                              match Nat.ble 89 i with
                              | true =>
                                  upPath_089
                              | false =>
                                  upPath_088
                  | false =>
                      match Nat.ble 84 i with
                      | true =>
                          match Nat.ble 86 i with
                          | true =>
                              match Nat.ble 87 i with
                              | true =>
                                  upPath_087
                              | false =>
                                  upPath_086
                          | false =>
                              match Nat.ble 85 i with
                              | true =>
                                  upPath_085
                              | false =>
                                  upPath_084
                      | false =>
                          match Nat.ble 82 i with
                          | true =>
                              match Nat.ble 83 i with
                              | true =>
                                  upPath_083
                              | false =>
                                  upPath_082
                          | false =>
                              match Nat.ble 81 i with
                              | true =>
                                  upPath_081
                              | false =>
                                  upPath_080
              | false =>
                  match Nat.ble 72 i with
                  | true =>
                      match Nat.ble 76 i with
                      | true =>
                          match Nat.ble 78 i with
                          | true =>
                              match Nat.ble 79 i with
                              | true =>
                                  upPath_079
                              | false =>
                                  upPath_078
                          | false =>
                              match Nat.ble 77 i with
                              | true =>
                                  upPath_077
                              | false =>
                                  upPath_076
                      | false =>
                          match Nat.ble 74 i with
                          | true =>
                              match Nat.ble 75 i with
                              | true =>
                                  upPath_075
                              | false =>
                                  upPath_074
                          | false =>
                              match Nat.ble 73 i with
                              | true =>
                                  upPath_073
                              | false =>
                                  upPath_072
                  | false =>
                      match Nat.ble 68 i with
                      | true =>
                          match Nat.ble 70 i with
                          | true =>
                              match Nat.ble 71 i with
                              | true =>
                                  upPath_071
                              | false =>
                                  upPath_070
                          | false =>
                              match Nat.ble 69 i with
                              | true =>
                                  upPath_069
                              | false =>
                                  upPath_068
                      | false =>
                          match Nat.ble 66 i with
                          | true =>
                              match Nat.ble 67 i with
                              | true =>
                                  upPath_067
                              | false =>
                                  upPath_066
                          | false =>
                              match Nat.ble 65 i with
                              | true =>
                                  upPath_065
                              | false =>
                                  upPath_064
      | false =>
          match Nat.ble 32 i with
          | true =>
              match Nat.ble 48 i with
              | true =>
                  match Nat.ble 56 i with
                  | true =>
                      match Nat.ble 60 i with
                      | true =>
                          match Nat.ble 62 i with
                          | true =>
                              match Nat.ble 63 i with
                              | true =>
                                  upPath_063
                              | false =>
                                  upPath_062
                          | false =>
                              match Nat.ble 61 i with
                              | true =>
                                  upPath_061
                              | false =>
                                  upPath_060
                      | false =>
                          match Nat.ble 58 i with
                          | true =>
                              match Nat.ble 59 i with
                              | true =>
                                  upPath_059
                              | false =>
                                  upPath_058
                          | false =>
                              match Nat.ble 57 i with
                              | true =>
                                  upPath_057
                              | false =>
                                  upPath_056
                  | false =>
                      match Nat.ble 52 i with
                      | true =>
                          match Nat.ble 54 i with
                          | true =>
                              match Nat.ble 55 i with
                              | true =>
                                  upPath_055
                              | false =>
                                  upPath_054
                          | false =>
                              match Nat.ble 53 i with
                              | true =>
                                  upPath_053
                              | false =>
                                  upPath_052
                      | false =>
                          match Nat.ble 50 i with
                          | true =>
                              match Nat.ble 51 i with
                              | true =>
                                  upPath_051
                              | false =>
                                  upPath_050
                          | false =>
                              match Nat.ble 49 i with
                              | true =>
                                  upPath_049
                              | false =>
                                  upPath_048
              | false =>
                  match Nat.ble 40 i with
                  | true =>
                      match Nat.ble 44 i with
                      | true =>
                          match Nat.ble 46 i with
                          | true =>
                              match Nat.ble 47 i with
                              | true =>
                                  upPath_047
                              | false =>
                                  upPath_046
                          | false =>
                              match Nat.ble 45 i with
                              | true =>
                                  upPath_045
                              | false =>
                                  upPath_044
                      | false =>
                          match Nat.ble 42 i with
                          | true =>
                              match Nat.ble 43 i with
                              | true =>
                                  upPath_043
                              | false =>
                                  upPath_042
                          | false =>
                              match Nat.ble 41 i with
                              | true =>
                                  upPath_041
                              | false =>
                                  upPath_040
                  | false =>
                      match Nat.ble 36 i with
                      | true =>
                          match Nat.ble 38 i with
                          | true =>
                              match Nat.ble 39 i with
                              | true =>
                                  upPath_039
                              | false =>
                                  upPath_038
                          | false =>
                              match Nat.ble 37 i with
                              | true =>
                                  upPath_037
                              | false =>
                                  upPath_036
                      | false =>
                          match Nat.ble 34 i with
                          | true =>
                              match Nat.ble 35 i with
                              | true =>
                                  upPath_035
                              | false =>
                                  upPath_034
                          | false =>
                              match Nat.ble 33 i with
                              | true =>
                                  upPath_033
                              | false =>
                                  upPath_032
          | false =>
              match Nat.ble 16 i with
              | true =>
                  match Nat.ble 24 i with
                  | true =>
                      match Nat.ble 28 i with
                      | true =>
                          match Nat.ble 30 i with
                          | true =>
                              match Nat.ble 31 i with
                              | true =>
                                  upPath_031
                              | false =>
                                  upPath_030
                          | false =>
                              match Nat.ble 29 i with
                              | true =>
                                  upPath_029
                              | false =>
                                  upPath_028
                      | false =>
                          match Nat.ble 26 i with
                          | true =>
                              match Nat.ble 27 i with
                              | true =>
                                  upPath_027
                              | false =>
                                  upPath_026
                          | false =>
                              match Nat.ble 25 i with
                              | true =>
                                  upPath_025
                              | false =>
                                  upPath_024
                  | false =>
                      match Nat.ble 20 i with
                      | true =>
                          match Nat.ble 22 i with
                          | true =>
                              match Nat.ble 23 i with
                              | true =>
                                  upPath_023
                              | false =>
                                  upPath_022
                          | false =>
                              match Nat.ble 21 i with
                              | true =>
                                  upPath_021
                              | false =>
                                  upPath_020
                      | false =>
                          match Nat.ble 18 i with
                          | true =>
                              match Nat.ble 19 i with
                              | true =>
                                  upPath_019
                              | false =>
                                  upPath_018
                          | false =>
                              match Nat.ble 17 i with
                              | true =>
                                  upPath_017
                              | false =>
                                  upPath_016
              | false =>
                  match Nat.ble 8 i with
                  | true =>
                      match Nat.ble 12 i with
                      | true =>
                          match Nat.ble 14 i with
                          | true =>
                              match Nat.ble 15 i with
                              | true =>
                                  upPath_015
                              | false =>
                                  upPath_014
                          | false =>
                              match Nat.ble 13 i with
                              | true =>
                                  upPath_013
                              | false =>
                                  upPath_012
                      | false =>
                          match Nat.ble 10 i with
                          | true =>
                              match Nat.ble 11 i with
                              | true =>
                                  upPath_011
                              | false =>
                                  upPath_010
                          | false =>
                              match Nat.ble 9 i with
                              | true =>
                                  upPath_009
                              | false =>
                                  upPath_008
                  | false =>
                      match Nat.ble 4 i with
                      | true =>
                          match Nat.ble 6 i with
                          | true =>
                              match Nat.ble 7 i with
                              | true =>
                                  upPath_007
                              | false =>
                                  upPath_006
                          | false =>
                              match Nat.ble 5 i with
                              | true =>
                                  upPath_005
                              | false =>
                                  upPath_004
                      | false =>
                          match Nat.ble 2 i with
                          | true =>
                              match Nat.ble 3 i with
                              | true =>
                                  upPath_003
                              | false =>
                                  upPath_002
                          | false =>
                              match Nat.ble 1 i with
                              | true =>
                                  upPath_001
                              | false =>
                                  upPath_000

def upPanelState (i : Nat) : UpperPanelState :=
  match Nat.ble 128 i with
  | true =>
      match Nat.ble 192 i with
      | true =>
          match Nat.ble 224 i with
          | true =>
              match Nat.ble 240 i with
              | true =>
                  match Nat.ble 248 i with
                  | true =>
                      match Nat.ble 252 i with
                      | true =>
                          match Nat.ble 254 i with
                          | true =>
                              match Nat.ble 255 i with
                              | true =>
                                  (upMP_255, upHP_255, upL_255, upAct_255, upPolys_255)
                              | false =>
                                  (upMP_254, upHP_254, upL_254, upAct_254, upPolys_254)
                          | false =>
                              match Nat.ble 253 i with
                              | true =>
                                  (upMP_253, upHP_253, upL_253, upAct_253, upPolys_253)
                              | false =>
                                  (upMP_252, upHP_252, upL_252, upAct_252, upPolys_252)
                      | false =>
                          match Nat.ble 250 i with
                          | true =>
                              match Nat.ble 251 i with
                              | true =>
                                  (upMP_251, upHP_251, upL_251, upAct_251, upPolys_251)
                              | false =>
                                  (upMP_250, upHP_250, upL_250, upAct_250, upPolys_250)
                          | false =>
                              match Nat.ble 249 i with
                              | true =>
                                  (upMP_249, upHP_249, upL_249, upAct_249, upPolys_249)
                              | false =>
                                  (upMP_248, upHP_248, upL_248, upAct_248, upPolys_248)
                  | false =>
                      match Nat.ble 244 i with
                      | true =>
                          match Nat.ble 246 i with
                          | true =>
                              match Nat.ble 247 i with
                              | true =>
                                  (upMP_247, upHP_247, upL_247, upAct_247, upPolys_247)
                              | false =>
                                  (upMP_246, upHP_246, upL_246, upAct_246, upPolys_246)
                          | false =>
                              match Nat.ble 245 i with
                              | true =>
                                  (upMP_245, upHP_245, upL_245, upAct_245, upPolys_245)
                              | false =>
                                  (upMP_244, upHP_244, upL_244, upAct_244, upPolys_244)
                      | false =>
                          match Nat.ble 242 i with
                          | true =>
                              match Nat.ble 243 i with
                              | true =>
                                  (upMP_243, upHP_243, upL_243, upAct_243, upPolys_243)
                              | false =>
                                  (upMP_242, upHP_242, upL_242, upAct_242, upPolys_242)
                          | false =>
                              match Nat.ble 241 i with
                              | true =>
                                  (upMP_241, upHP_241, upL_241, upAct_241, upPolys_241)
                              | false =>
                                  (upMP_240, upHP_240, upL_240, upAct_240, upPolys_240)
              | false =>
                  match Nat.ble 232 i with
                  | true =>
                      match Nat.ble 236 i with
                      | true =>
                          match Nat.ble 238 i with
                          | true =>
                              match Nat.ble 239 i with
                              | true =>
                                  (upMP_239, upHP_239, upL_239, upAct_239, upPolys_239)
                              | false =>
                                  (upMP_238, upHP_238, upL_238, upAct_238, upPolys_238)
                          | false =>
                              match Nat.ble 237 i with
                              | true =>
                                  (upMP_237, upHP_237, upL_237, upAct_237, upPolys_237)
                              | false =>
                                  (upMP_236, upHP_236, upL_236, upAct_236, upPolys_236)
                      | false =>
                          match Nat.ble 234 i with
                          | true =>
                              match Nat.ble 235 i with
                              | true =>
                                  (upMP_235, upHP_235, upL_235, upAct_235, upPolys_235)
                              | false =>
                                  (upMP_234, upHP_234, upL_234, upAct_234, upPolys_234)
                          | false =>
                              match Nat.ble 233 i with
                              | true =>
                                  (upMP_233, upHP_233, upL_233, upAct_233, upPolys_233)
                              | false =>
                                  (upMP_232, upHP_232, upL_232, upAct_232, upPolys_232)
                  | false =>
                      match Nat.ble 228 i with
                      | true =>
                          match Nat.ble 230 i with
                          | true =>
                              match Nat.ble 231 i with
                              | true =>
                                  (upMP_231, upHP_231, upL_231, upAct_231, upPolys_231)
                              | false =>
                                  (upMP_230, upHP_230, upL_230, upAct_230, upPolys_230)
                          | false =>
                              match Nat.ble 229 i with
                              | true =>
                                  (upMP_229, upHP_229, upL_229, upAct_229, upPolys_229)
                              | false =>
                                  (upMP_228, upHP_228, upL_228, upAct_228, upPolys_228)
                      | false =>
                          match Nat.ble 226 i with
                          | true =>
                              match Nat.ble 227 i with
                              | true =>
                                  (upMP_227, upHP_227, upL_227, upAct_227, upPolys_227)
                              | false =>
                                  (upMP_226, upHP_226, upL_226, upAct_226, upPolys_226)
                          | false =>
                              match Nat.ble 225 i with
                              | true =>
                                  (upMP_225, upHP_225, upL_225, upAct_225, upPolys_225)
                              | false =>
                                  (upMP_224, upHP_224, upL_224, upAct_224, upPolys_224)
          | false =>
              match Nat.ble 208 i with
              | true =>
                  match Nat.ble 216 i with
                  | true =>
                      match Nat.ble 220 i with
                      | true =>
                          match Nat.ble 222 i with
                          | true =>
                              match Nat.ble 223 i with
                              | true =>
                                  (upMP_223, upHP_223, upL_223, upAct_223, upPolys_223)
                              | false =>
                                  (upMP_222, upHP_222, upL_222, upAct_222, upPolys_222)
                          | false =>
                              match Nat.ble 221 i with
                              | true =>
                                  (upMP_221, upHP_221, upL_221, upAct_221, upPolys_221)
                              | false =>
                                  (upMP_220, upHP_220, upL_220, upAct_220, upPolys_220)
                      | false =>
                          match Nat.ble 218 i with
                          | true =>
                              match Nat.ble 219 i with
                              | true =>
                                  (upMP_219, upHP_219, upL_219, upAct_219, upPolys_219)
                              | false =>
                                  (upMP_218, upHP_218, upL_218, upAct_218, upPolys_218)
                          | false =>
                              match Nat.ble 217 i with
                              | true =>
                                  (upMP_217, upHP_217, upL_217, upAct_217, upPolys_217)
                              | false =>
                                  (upMP_216, upHP_216, upL_216, upAct_216, upPolys_216)
                  | false =>
                      match Nat.ble 212 i with
                      | true =>
                          match Nat.ble 214 i with
                          | true =>
                              match Nat.ble 215 i with
                              | true =>
                                  (upMP_215, upHP_215, upL_215, upAct_215, upPolys_215)
                              | false =>
                                  (upMP_214, upHP_214, upL_214, upAct_214, upPolys_214)
                          | false =>
                              match Nat.ble 213 i with
                              | true =>
                                  (upMP_213, upHP_213, upL_213, upAct_213, upPolys_213)
                              | false =>
                                  (upMP_212, upHP_212, upL_212, upAct_212, upPolys_212)
                      | false =>
                          match Nat.ble 210 i with
                          | true =>
                              match Nat.ble 211 i with
                              | true =>
                                  (upMP_211, upHP_211, upL_211, upAct_211, upPolys_211)
                              | false =>
                                  (upMP_210, upHP_210, upL_210, upAct_210, upPolys_210)
                          | false =>
                              match Nat.ble 209 i with
                              | true =>
                                  (upMP_209, upHP_209, upL_209, upAct_209, upPolys_209)
                              | false =>
                                  (upMP_208, upHP_208, upL_208, upAct_208, upPolys_208)
              | false =>
                  match Nat.ble 200 i with
                  | true =>
                      match Nat.ble 204 i with
                      | true =>
                          match Nat.ble 206 i with
                          | true =>
                              match Nat.ble 207 i with
                              | true =>
                                  (upMP_207, upHP_207, upL_207, upAct_207, upPolys_207)
                              | false =>
                                  (upMP_206, upHP_206, upL_206, upAct_206, upPolys_206)
                          | false =>
                              match Nat.ble 205 i with
                              | true =>
                                  (upMP_205, upHP_205, upL_205, upAct_205, upPolys_205)
                              | false =>
                                  (upMP_204, upHP_204, upL_204, upAct_204, upPolys_204)
                      | false =>
                          match Nat.ble 202 i with
                          | true =>
                              match Nat.ble 203 i with
                              | true =>
                                  (upMP_203, upHP_203, upL_203, upAct_203, upPolys_203)
                              | false =>
                                  (upMP_202, upHP_202, upL_202, upAct_202, upPolys_202)
                          | false =>
                              match Nat.ble 201 i with
                              | true =>
                                  (upMP_201, upHP_201, upL_201, upAct_201, upPolys_201)
                              | false =>
                                  (upMP_200, upHP_200, upL_200, upAct_200, upPolys_200)
                  | false =>
                      match Nat.ble 196 i with
                      | true =>
                          match Nat.ble 198 i with
                          | true =>
                              match Nat.ble 199 i with
                              | true =>
                                  (upMP_199, upHP_199, upL_199, upAct_199, upPolys_199)
                              | false =>
                                  (upMP_198, upHP_198, upL_198, upAct_198, upPolys_198)
                          | false =>
                              match Nat.ble 197 i with
                              | true =>
                                  (upMP_197, upHP_197, upL_197, upAct_197, upPolys_197)
                              | false =>
                                  (upMP_196, upHP_196, upL_196, upAct_196, upPolys_196)
                      | false =>
                          match Nat.ble 194 i with
                          | true =>
                              match Nat.ble 195 i with
                              | true =>
                                  (upMP_195, upHP_195, upL_195, upAct_195, upPolys_195)
                              | false =>
                                  (upMP_194, upHP_194, upL_194, upAct_194, upPolys_194)
                          | false =>
                              match Nat.ble 193 i with
                              | true =>
                                  (upMP_193, upHP_193, upL_193, upAct_193, upPolys_193)
                              | false =>
                                  (upMP_192, upHP_192, upL_192, upAct_192, upPolys_192)
      | false =>
          match Nat.ble 160 i with
          | true =>
              match Nat.ble 176 i with
              | true =>
                  match Nat.ble 184 i with
                  | true =>
                      match Nat.ble 188 i with
                      | true =>
                          match Nat.ble 190 i with
                          | true =>
                              match Nat.ble 191 i with
                              | true =>
                                  (upMP_191, upHP_191, upL_191, upAct_191, upPolys_191)
                              | false =>
                                  (upMP_190, upHP_190, upL_190, upAct_190, upPolys_190)
                          | false =>
                              match Nat.ble 189 i with
                              | true =>
                                  (upMP_189, upHP_189, upL_189, upAct_189, upPolys_189)
                              | false =>
                                  (upMP_188, upHP_188, upL_188, upAct_188, upPolys_188)
                      | false =>
                          match Nat.ble 186 i with
                          | true =>
                              match Nat.ble 187 i with
                              | true =>
                                  (upMP_187, upHP_187, upL_187, upAct_187, upPolys_187)
                              | false =>
                                  (upMP_186, upHP_186, upL_186, upAct_186, upPolys_186)
                          | false =>
                              match Nat.ble 185 i with
                              | true =>
                                  (upMP_185, upHP_185, upL_185, upAct_185, upPolys_185)
                              | false =>
                                  (upMP_184, upHP_184, upL_184, upAct_184, upPolys_184)
                  | false =>
                      match Nat.ble 180 i with
                      | true =>
                          match Nat.ble 182 i with
                          | true =>
                              match Nat.ble 183 i with
                              | true =>
                                  (upMP_183, upHP_183, upL_183, upAct_183, upPolys_183)
                              | false =>
                                  (upMP_182, upHP_182, upL_182, upAct_182, upPolys_182)
                          | false =>
                              match Nat.ble 181 i with
                              | true =>
                                  (upMP_181, upHP_181, upL_181, upAct_181, upPolys_181)
                              | false =>
                                  (upMP_180, upHP_180, upL_180, upAct_180, upPolys_180)
                      | false =>
                          match Nat.ble 178 i with
                          | true =>
                              match Nat.ble 179 i with
                              | true =>
                                  (upMP_179, upHP_179, upL_179, upAct_179, upPolys_179)
                              | false =>
                                  (upMP_178, upHP_178, upL_178, upAct_178, upPolys_178)
                          | false =>
                              match Nat.ble 177 i with
                              | true =>
                                  (upMP_177, upHP_177, upL_177, upAct_177, upPolys_177)
                              | false =>
                                  (upMP_176, upHP_176, upL_176, upAct_176, upPolys_176)
              | false =>
                  match Nat.ble 168 i with
                  | true =>
                      match Nat.ble 172 i with
                      | true =>
                          match Nat.ble 174 i with
                          | true =>
                              match Nat.ble 175 i with
                              | true =>
                                  (upMP_175, upHP_175, upL_175, upAct_175, upPolys_175)
                              | false =>
                                  (upMP_174, upHP_174, upL_174, upAct_174, upPolys_174)
                          | false =>
                              match Nat.ble 173 i with
                              | true =>
                                  (upMP_173, upHP_173, upL_173, upAct_173, upPolys_173)
                              | false =>
                                  (upMP_172, upHP_172, upL_172, upAct_172, upPolys_172)
                      | false =>
                          match Nat.ble 170 i with
                          | true =>
                              match Nat.ble 171 i with
                              | true =>
                                  (upMP_171, upHP_171, upL_171, upAct_171, upPolys_171)
                              | false =>
                                  (upMP_170, upHP_170, upL_170, upAct_170, upPolys_170)
                          | false =>
                              match Nat.ble 169 i with
                              | true =>
                                  (upMP_169, upHP_169, upL_169, upAct_169, upPolys_169)
                              | false =>
                                  (upMP_168, upHP_168, upL_168, upAct_168, upPolys_168)
                  | false =>
                      match Nat.ble 164 i with
                      | true =>
                          match Nat.ble 166 i with
                          | true =>
                              match Nat.ble 167 i with
                              | true =>
                                  (upMP_167, upHP_167, upL_167, upAct_167, upPolys_167)
                              | false =>
                                  (upMP_166, upHP_166, upL_166, upAct_166, upPolys_166)
                          | false =>
                              match Nat.ble 165 i with
                              | true =>
                                  (upMP_165, upHP_165, upL_165, upAct_165, upPolys_165)
                              | false =>
                                  (upMP_164, upHP_164, upL_164, upAct_164, upPolys_164)
                      | false =>
                          match Nat.ble 162 i with
                          | true =>
                              match Nat.ble 163 i with
                              | true =>
                                  (upMP_163, upHP_163, upL_163, upAct_163, upPolys_163)
                              | false =>
                                  (upMP_162, upHP_162, upL_162, upAct_162, upPolys_162)
                          | false =>
                              match Nat.ble 161 i with
                              | true =>
                                  (upMP_161, upHP_161, upL_161, upAct_161, upPolys_161)
                              | false =>
                                  (upMP_160, upHP_160, upL_160, upAct_160, upPolys_160)
          | false =>
              match Nat.ble 144 i with
              | true =>
                  match Nat.ble 152 i with
                  | true =>
                      match Nat.ble 156 i with
                      | true =>
                          match Nat.ble 158 i with
                          | true =>
                              match Nat.ble 159 i with
                              | true =>
                                  (upMP_159, upHP_159, upL_159, upAct_159, upPolys_159)
                              | false =>
                                  (upMP_158, upHP_158, upL_158, upAct_158, upPolys_158)
                          | false =>
                              match Nat.ble 157 i with
                              | true =>
                                  (upMP_157, upHP_157, upL_157, upAct_157, upPolys_157)
                              | false =>
                                  (upMP_156, upHP_156, upL_156, upAct_156, upPolys_156)
                      | false =>
                          match Nat.ble 154 i with
                          | true =>
                              match Nat.ble 155 i with
                              | true =>
                                  (upMP_155, upHP_155, upL_155, upAct_155, upPolys_155)
                              | false =>
                                  (upMP_154, upHP_154, upL_154, upAct_154, upPolys_154)
                          | false =>
                              match Nat.ble 153 i with
                              | true =>
                                  (upMP_153, upHP_153, upL_153, upAct_153, upPolys_153)
                              | false =>
                                  (upMP_152, upHP_152, upL_152, upAct_152, upPolys_152)
                  | false =>
                      match Nat.ble 148 i with
                      | true =>
                          match Nat.ble 150 i with
                          | true =>
                              match Nat.ble 151 i with
                              | true =>
                                  (upMP_151, upHP_151, upL_151, upAct_151, upPolys_151)
                              | false =>
                                  (upMP_150, upHP_150, upL_150, upAct_150, upPolys_150)
                          | false =>
                              match Nat.ble 149 i with
                              | true =>
                                  (upMP_149, upHP_149, upL_149, upAct_149, upPolys_149)
                              | false =>
                                  (upMP_148, upHP_148, upL_148, upAct_148, upPolys_148)
                      | false =>
                          match Nat.ble 146 i with
                          | true =>
                              match Nat.ble 147 i with
                              | true =>
                                  (upMP_147, upHP_147, upL_147, upAct_147, upPolys_147)
                              | false =>
                                  (upMP_146, upHP_146, upL_146, upAct_146, upPolys_146)
                          | false =>
                              match Nat.ble 145 i with
                              | true =>
                                  (upMP_145, upHP_145, upL_145, upAct_145, upPolys_145)
                              | false =>
                                  (upMP_144, upHP_144, upL_144, upAct_144, upPolys_144)
              | false =>
                  match Nat.ble 136 i with
                  | true =>
                      match Nat.ble 140 i with
                      | true =>
                          match Nat.ble 142 i with
                          | true =>
                              match Nat.ble 143 i with
                              | true =>
                                  (upMP_143, upHP_143, upL_143, upAct_143, upPolys_143)
                              | false =>
                                  (upMP_142, upHP_142, upL_142, upAct_142, upPolys_142)
                          | false =>
                              match Nat.ble 141 i with
                              | true =>
                                  (upMP_141, upHP_141, upL_141, upAct_141, upPolys_141)
                              | false =>
                                  (upMP_140, upHP_140, upL_140, upAct_140, upPolys_140)
                      | false =>
                          match Nat.ble 138 i with
                          | true =>
                              match Nat.ble 139 i with
                              | true =>
                                  (upMP_139, upHP_139, upL_139, upAct_139, upPolys_139)
                              | false =>
                                  (upMP_138, upHP_138, upL_138, upAct_138, upPolys_138)
                          | false =>
                              match Nat.ble 137 i with
                              | true =>
                                  (upMP_137, upHP_137, upL_137, upAct_137, upPolys_137)
                              | false =>
                                  (upMP_136, upHP_136, upL_136, upAct_136, upPolys_136)
                  | false =>
                      match Nat.ble 132 i with
                      | true =>
                          match Nat.ble 134 i with
                          | true =>
                              match Nat.ble 135 i with
                              | true =>
                                  (upMP_135, upHP_135, upL_135, upAct_135, upPolys_135)
                              | false =>
                                  (upMP_134, upHP_134, upL_134, upAct_134, upPolys_134)
                          | false =>
                              match Nat.ble 133 i with
                              | true =>
                                  (upMP_133, upHP_133, upL_133, upAct_133, upPolys_133)
                              | false =>
                                  (upMP_132, upHP_132, upL_132, upAct_132, upPolys_132)
                      | false =>
                          match Nat.ble 130 i with
                          | true =>
                              match Nat.ble 131 i with
                              | true =>
                                  (upMP_131, upHP_131, upL_131, upAct_131, upPolys_131)
                              | false =>
                                  (upMP_130, upHP_130, upL_130, upAct_130, upPolys_130)
                          | false =>
                              match Nat.ble 129 i with
                              | true =>
                                  (upMP_129, upHP_129, upL_129, upAct_129, upPolys_129)
                              | false =>
                                  (upMP_128, upHP_128, upL_128, upAct_128, upPolys_128)
  | false =>
      match Nat.ble 64 i with
      | true =>
          match Nat.ble 96 i with
          | true =>
              match Nat.ble 112 i with
              | true =>
                  match Nat.ble 120 i with
                  | true =>
                      match Nat.ble 124 i with
                      | true =>
                          match Nat.ble 126 i with
                          | true =>
                              match Nat.ble 127 i with
                              | true =>
                                  (upMP_127, upHP_127, upL_127, upAct_127, upPolys_127)
                              | false =>
                                  (upMP_126, upHP_126, upL_126, upAct_126, upPolys_126)
                          | false =>
                              match Nat.ble 125 i with
                              | true =>
                                  (upMP_125, upHP_125, upL_125, upAct_125, upPolys_125)
                              | false =>
                                  (upMP_124, upHP_124, upL_124, upAct_124, upPolys_124)
                      | false =>
                          match Nat.ble 122 i with
                          | true =>
                              match Nat.ble 123 i with
                              | true =>
                                  (upMP_123, upHP_123, upL_123, upAct_123, upPolys_123)
                              | false =>
                                  (upMP_122, upHP_122, upL_122, upAct_122, upPolys_122)
                          | false =>
                              match Nat.ble 121 i with
                              | true =>
                                  (upMP_121, upHP_121, upL_121, upAct_121, upPolys_121)
                              | false =>
                                  (upMP_120, upHP_120, upL_120, upAct_120, upPolys_120)
                  | false =>
                      match Nat.ble 116 i with
                      | true =>
                          match Nat.ble 118 i with
                          | true =>
                              match Nat.ble 119 i with
                              | true =>
                                  (upMP_119, upHP_119, upL_119, upAct_119, upPolys_119)
                              | false =>
                                  (upMP_118, upHP_118, upL_118, upAct_118, upPolys_118)
                          | false =>
                              match Nat.ble 117 i with
                              | true =>
                                  (upMP_117, upHP_117, upL_117, upAct_117, upPolys_117)
                              | false =>
                                  (upMP_116, upHP_116, upL_116, upAct_116, upPolys_116)
                      | false =>
                          match Nat.ble 114 i with
                          | true =>
                              match Nat.ble 115 i with
                              | true =>
                                  (upMP_115, upHP_115, upL_115, upAct_115, upPolys_115)
                              | false =>
                                  (upMP_114, upHP_114, upL_114, upAct_114, upPolys_114)
                          | false =>
                              match Nat.ble 113 i with
                              | true =>
                                  (upMP_113, upHP_113, upL_113, upAct_113, upPolys_113)
                              | false =>
                                  (upMP_112, upHP_112, upL_112, upAct_112, upPolys_112)
              | false =>
                  match Nat.ble 104 i with
                  | true =>
                      match Nat.ble 108 i with
                      | true =>
                          match Nat.ble 110 i with
                          | true =>
                              match Nat.ble 111 i with
                              | true =>
                                  (upMP_111, upHP_111, upL_111, upAct_111, upPolys_111)
                              | false =>
                                  (upMP_110, upHP_110, upL_110, upAct_110, upPolys_110)
                          | false =>
                              match Nat.ble 109 i with
                              | true =>
                                  (upMP_109, upHP_109, upL_109, upAct_109, upPolys_109)
                              | false =>
                                  (upMP_108, upHP_108, upL_108, upAct_108, upPolys_108)
                      | false =>
                          match Nat.ble 106 i with
                          | true =>
                              match Nat.ble 107 i with
                              | true =>
                                  (upMP_107, upHP_107, upL_107, upAct_107, upPolys_107)
                              | false =>
                                  (upMP_106, upHP_106, upL_106, upAct_106, upPolys_106)
                          | false =>
                              match Nat.ble 105 i with
                              | true =>
                                  (upMP_105, upHP_105, upL_105, upAct_105, upPolys_105)
                              | false =>
                                  (upMP_104, upHP_104, upL_104, upAct_104, upPolys_104)
                  | false =>
                      match Nat.ble 100 i with
                      | true =>
                          match Nat.ble 102 i with
                          | true =>
                              match Nat.ble 103 i with
                              | true =>
                                  (upMP_103, upHP_103, upL_103, upAct_103, upPolys_103)
                              | false =>
                                  (upMP_102, upHP_102, upL_102, upAct_102, upPolys_102)
                          | false =>
                              match Nat.ble 101 i with
                              | true =>
                                  (upMP_101, upHP_101, upL_101, upAct_101, upPolys_101)
                              | false =>
                                  (upMP_100, upHP_100, upL_100, upAct_100, upPolys_100)
                      | false =>
                          match Nat.ble 98 i with
                          | true =>
                              match Nat.ble 99 i with
                              | true =>
                                  (upMP_099, upHP_099, upL_099, upAct_099, upPolys_099)
                              | false =>
                                  (upMP_098, upHP_098, upL_098, upAct_098, upPolys_098)
                          | false =>
                              match Nat.ble 97 i with
                              | true =>
                                  (upMP_097, upHP_097, upL_097, upAct_097, upPolys_097)
                              | false =>
                                  (upMP_096, upHP_096, upL_096, upAct_096, upPolys_096)
          | false =>
              match Nat.ble 80 i with
              | true =>
                  match Nat.ble 88 i with
                  | true =>
                      match Nat.ble 92 i with
                      | true =>
                          match Nat.ble 94 i with
                          | true =>
                              match Nat.ble 95 i with
                              | true =>
                                  (upMP_095, upHP_095, upL_095, upAct_095, upPolys_095)
                              | false =>
                                  (upMP_094, upHP_094, upL_094, upAct_094, upPolys_094)
                          | false =>
                              match Nat.ble 93 i with
                              | true =>
                                  (upMP_093, upHP_093, upL_093, upAct_093, upPolys_093)
                              | false =>
                                  (upMP_092, upHP_092, upL_092, upAct_092, upPolys_092)
                      | false =>
                          match Nat.ble 90 i with
                          | true =>
                              match Nat.ble 91 i with
                              | true =>
                                  (upMP_091, upHP_091, upL_091, upAct_091, upPolys_091)
                              | false =>
                                  (upMP_090, upHP_090, upL_090, upAct_090, upPolys_090)
                          | false =>
                              match Nat.ble 89 i with
                              | true =>
                                  (upMP_089, upHP_089, upL_089, upAct_089, upPolys_089)
                              | false =>
                                  (upMP_088, upHP_088, upL_088, upAct_088, upPolys_088)
                  | false =>
                      match Nat.ble 84 i with
                      | true =>
                          match Nat.ble 86 i with
                          | true =>
                              match Nat.ble 87 i with
                              | true =>
                                  (upMP_087, upHP_087, upL_087, upAct_087, upPolys_087)
                              | false =>
                                  (upMP_086, upHP_086, upL_086, upAct_086, upPolys_086)
                          | false =>
                              match Nat.ble 85 i with
                              | true =>
                                  (upMP_085, upHP_085, upL_085, upAct_085, upPolys_085)
                              | false =>
                                  (upMP_084, upHP_084, upL_084, upAct_084, upPolys_084)
                      | false =>
                          match Nat.ble 82 i with
                          | true =>
                              match Nat.ble 83 i with
                              | true =>
                                  (upMP_083, upHP_083, upL_083, upAct_083, upPolys_083)
                              | false =>
                                  (upMP_082, upHP_082, upL_082, upAct_082, upPolys_082)
                          | false =>
                              match Nat.ble 81 i with
                              | true =>
                                  (upMP_081, upHP_081, upL_081, upAct_081, upPolys_081)
                              | false =>
                                  (upMP_080, upHP_080, upL_080, upAct_080, upPolys_080)
              | false =>
                  match Nat.ble 72 i with
                  | true =>
                      match Nat.ble 76 i with
                      | true =>
                          match Nat.ble 78 i with
                          | true =>
                              match Nat.ble 79 i with
                              | true =>
                                  (upMP_079, upHP_079, upL_079, upAct_079, upPolys_079)
                              | false =>
                                  (upMP_078, upHP_078, upL_078, upAct_078, upPolys_078)
                          | false =>
                              match Nat.ble 77 i with
                              | true =>
                                  (upMP_077, upHP_077, upL_077, upAct_077, upPolys_077)
                              | false =>
                                  (upMP_076, upHP_076, upL_076, upAct_076, upPolys_076)
                      | false =>
                          match Nat.ble 74 i with
                          | true =>
                              match Nat.ble 75 i with
                              | true =>
                                  (upMP_075, upHP_075, upL_075, upAct_075, upPolys_075)
                              | false =>
                                  (upMP_074, upHP_074, upL_074, upAct_074, upPolys_074)
                          | false =>
                              match Nat.ble 73 i with
                              | true =>
                                  (upMP_073, upHP_073, upL_073, upAct_073, upPolys_073)
                              | false =>
                                  (upMP_072, upHP_072, upL_072, upAct_072, upPolys_072)
                  | false =>
                      match Nat.ble 68 i with
                      | true =>
                          match Nat.ble 70 i with
                          | true =>
                              match Nat.ble 71 i with
                              | true =>
                                  (upMP_071, upHP_071, upL_071, upAct_071, upPolys_071)
                              | false =>
                                  (upMP_070, upHP_070, upL_070, upAct_070, upPolys_070)
                          | false =>
                              match Nat.ble 69 i with
                              | true =>
                                  (upMP_069, upHP_069, upL_069, upAct_069, upPolys_069)
                              | false =>
                                  (upMP_068, upHP_068, upL_068, upAct_068, upPolys_068)
                      | false =>
                          match Nat.ble 66 i with
                          | true =>
                              match Nat.ble 67 i with
                              | true =>
                                  (upMP_067, upHP_067, upL_067, upAct_067, upPolys_067)
                              | false =>
                                  (upMP_066, upHP_066, upL_066, upAct_066, upPolys_066)
                          | false =>
                              match Nat.ble 65 i with
                              | true =>
                                  (upMP_065, upHP_065, upL_065, upAct_065, upPolys_065)
                              | false =>
                                  (upMP_064, upHP_064, upL_064, upAct_064, upPolys_064)
      | false =>
          match Nat.ble 32 i with
          | true =>
              match Nat.ble 48 i with
              | true =>
                  match Nat.ble 56 i with
                  | true =>
                      match Nat.ble 60 i with
                      | true =>
                          match Nat.ble 62 i with
                          | true =>
                              match Nat.ble 63 i with
                              | true =>
                                  (upMP_063, upHP_063, upL_063, upAct_063, upPolys_063)
                              | false =>
                                  (upMP_062, upHP_062, upL_062, upAct_062, upPolys_062)
                          | false =>
                              match Nat.ble 61 i with
                              | true =>
                                  (upMP_061, upHP_061, upL_061, upAct_061, upPolys_061)
                              | false =>
                                  (upMP_060, upHP_060, upL_060, upAct_060, upPolys_060)
                      | false =>
                          match Nat.ble 58 i with
                          | true =>
                              match Nat.ble 59 i with
                              | true =>
                                  (upMP_059, upHP_059, upL_059, upAct_059, upPolys_059)
                              | false =>
                                  (upMP_058, upHP_058, upL_058, upAct_058, upPolys_058)
                          | false =>
                              match Nat.ble 57 i with
                              | true =>
                                  (upMP_057, upHP_057, upL_057, upAct_057, upPolys_057)
                              | false =>
                                  (upMP_056, upHP_056, upL_056, upAct_056, upPolys_056)
                  | false =>
                      match Nat.ble 52 i with
                      | true =>
                          match Nat.ble 54 i with
                          | true =>
                              match Nat.ble 55 i with
                              | true =>
                                  (upMP_055, upHP_055, upL_055, upAct_055, upPolys_055)
                              | false =>
                                  (upMP_054, upHP_054, upL_054, upAct_054, upPolys_054)
                          | false =>
                              match Nat.ble 53 i with
                              | true =>
                                  (upMP_053, upHP_053, upL_053, upAct_053, upPolys_053)
                              | false =>
                                  (upMP_052, upHP_052, upL_052, upAct_052, upPolys_052)
                      | false =>
                          match Nat.ble 50 i with
                          | true =>
                              match Nat.ble 51 i with
                              | true =>
                                  (upMP_051, upHP_051, upL_051, upAct_051, upPolys_051)
                              | false =>
                                  (upMP_050, upHP_050, upL_050, upAct_050, upPolys_050)
                          | false =>
                              match Nat.ble 49 i with
                              | true =>
                                  (upMP_049, upHP_049, upL_049, upAct_049, upPolys_049)
                              | false =>
                                  (upMP_048, upHP_048, upL_048, upAct_048, upPolys_048)
              | false =>
                  match Nat.ble 40 i with
                  | true =>
                      match Nat.ble 44 i with
                      | true =>
                          match Nat.ble 46 i with
                          | true =>
                              match Nat.ble 47 i with
                              | true =>
                                  (upMP_047, upHP_047, upL_047, upAct_047, upPolys_047)
                              | false =>
                                  (upMP_046, upHP_046, upL_046, upAct_046, upPolys_046)
                          | false =>
                              match Nat.ble 45 i with
                              | true =>
                                  (upMP_045, upHP_045, upL_045, upAct_045, upPolys_045)
                              | false =>
                                  (upMP_044, upHP_044, upL_044, upAct_044, upPolys_044)
                      | false =>
                          match Nat.ble 42 i with
                          | true =>
                              match Nat.ble 43 i with
                              | true =>
                                  (upMP_043, upHP_043, upL_043, upAct_043, upPolys_043)
                              | false =>
                                  (upMP_042, upHP_042, upL_042, upAct_042, upPolys_042)
                          | false =>
                              match Nat.ble 41 i with
                              | true =>
                                  (upMP_041, upHP_041, upL_041, upAct_041, upPolys_041)
                              | false =>
                                  (upMP_040, upHP_040, upL_040, upAct_040, upPolys_040)
                  | false =>
                      match Nat.ble 36 i with
                      | true =>
                          match Nat.ble 38 i with
                          | true =>
                              match Nat.ble 39 i with
                              | true =>
                                  (upMP_039, upHP_039, upL_039, upAct_039, upPolys_039)
                              | false =>
                                  (upMP_038, upHP_038, upL_038, upAct_038, upPolys_038)
                          | false =>
                              match Nat.ble 37 i with
                              | true =>
                                  (upMP_037, upHP_037, upL_037, upAct_037, upPolys_037)
                              | false =>
                                  (upMP_036, upHP_036, upL_036, upAct_036, upPolys_036)
                      | false =>
                          match Nat.ble 34 i with
                          | true =>
                              match Nat.ble 35 i with
                              | true =>
                                  (upMP_035, upHP_035, upL_035, upAct_035, upPolys_035)
                              | false =>
                                  (upMP_034, upHP_034, upL_034, upAct_034, upPolys_034)
                          | false =>
                              match Nat.ble 33 i with
                              | true =>
                                  (upMP_033, upHP_033, upL_033, upAct_033, upPolys_033)
                              | false =>
                                  (upMP_032, upHP_032, upL_032, upAct_032, upPolys_032)
          | false =>
              match Nat.ble 16 i with
              | true =>
                  match Nat.ble 24 i with
                  | true =>
                      match Nat.ble 28 i with
                      | true =>
                          match Nat.ble 30 i with
                          | true =>
                              match Nat.ble 31 i with
                              | true =>
                                  (upMP_031, upHP_031, upL_031, upAct_031, upPolys_031)
                              | false =>
                                  (upMP_030, upHP_030, upL_030, upAct_030, upPolys_030)
                          | false =>
                              match Nat.ble 29 i with
                              | true =>
                                  (upMP_029, upHP_029, upL_029, upAct_029, upPolys_029)
                              | false =>
                                  (upMP_028, upHP_028, upL_028, upAct_028, upPolys_028)
                      | false =>
                          match Nat.ble 26 i with
                          | true =>
                              match Nat.ble 27 i with
                              | true =>
                                  (upMP_027, upHP_027, upL_027, upAct_027, upPolys_027)
                              | false =>
                                  (upMP_026, upHP_026, upL_026, upAct_026, upPolys_026)
                          | false =>
                              match Nat.ble 25 i with
                              | true =>
                                  (upMP_025, upHP_025, upL_025, upAct_025, upPolys_025)
                              | false =>
                                  (upMP_024, upHP_024, upL_024, upAct_024, upPolys_024)
                  | false =>
                      match Nat.ble 20 i with
                      | true =>
                          match Nat.ble 22 i with
                          | true =>
                              match Nat.ble 23 i with
                              | true =>
                                  (upMP_023, upHP_023, upL_023, upAct_023, upPolys_023)
                              | false =>
                                  (upMP_022, upHP_022, upL_022, upAct_022, upPolys_022)
                          | false =>
                              match Nat.ble 21 i with
                              | true =>
                                  (upMP_021, upHP_021, upL_021, upAct_021, upPolys_021)
                              | false =>
                                  (upMP_020, upHP_020, upL_020, upAct_020, upPolys_020)
                      | false =>
                          match Nat.ble 18 i with
                          | true =>
                              match Nat.ble 19 i with
                              | true =>
                                  (upMP_019, upHP_019, upL_019, upAct_019, upPolys_019)
                              | false =>
                                  (upMP_018, upHP_018, upL_018, upAct_018, upPolys_018)
                          | false =>
                              match Nat.ble 17 i with
                              | true =>
                                  (upMP_017, upHP_017, upL_017, upAct_017, upPolys_017)
                              | false =>
                                  (upMP_016, upHP_016, upL_016, upAct_016, upPolys_016)
              | false =>
                  match Nat.ble 8 i with
                  | true =>
                      match Nat.ble 12 i with
                      | true =>
                          match Nat.ble 14 i with
                          | true =>
                              match Nat.ble 15 i with
                              | true =>
                                  (upMP_015, upHP_015, upL_015, upAct_015, upPolys_015)
                              | false =>
                                  (upMP_014, upHP_014, upL_014, upAct_014, upPolys_014)
                          | false =>
                              match Nat.ble 13 i with
                              | true =>
                                  (upMP_013, upHP_013, upL_013, upAct_013, upPolys_013)
                              | false =>
                                  (upMP_012, upHP_012, upL_012, upAct_012, upPolys_012)
                      | false =>
                          match Nat.ble 10 i with
                          | true =>
                              match Nat.ble 11 i with
                              | true =>
                                  (upMP_011, upHP_011, upL_011, upAct_011, upPolys_011)
                              | false =>
                                  (upMP_010, upHP_010, upL_010, upAct_010, upPolys_010)
                          | false =>
                              match Nat.ble 9 i with
                              | true =>
                                  (upMP_009, upHP_009, upL_009, upAct_009, upPolys_009)
                              | false =>
                                  (upMP_008, upHP_008, upL_008, upAct_008, upPolys_008)
                  | false =>
                      match Nat.ble 4 i with
                      | true =>
                          match Nat.ble 6 i with
                          | true =>
                              match Nat.ble 7 i with
                              | true =>
                                  (upMP_007, upHP_007, upL_007, upAct_007, upPolys_007)
                              | false =>
                                  (upMP_006, upHP_006, upL_006, upAct_006, upPolys_006)
                          | false =>
                              match Nat.ble 5 i with
                              | true =>
                                  (upMP_005, upHP_005, upL_005, upAct_005, upPolys_005)
                              | false =>
                                  (upMP_004, upHP_004, upL_004, upAct_004, upPolys_004)
                      | false =>
                          match Nat.ble 2 i with
                          | true =>
                              match Nat.ble 3 i with
                              | true =>
                                  (upMP_003, upHP_003, upL_003, upAct_003, upPolys_003)
                              | false =>
                                  (upMP_002, upHP_002, upL_002, upAct_002, upPolys_002)
                          | false =>
                              match Nat.ble 1 i with
                              | true =>
                                  (upMP_001, upHP_001, upL_001, upAct_001, upPolys_001)
                              | false =>
                                  (upMP_000, upHP_000, upL_000, upAct_000, upPolys_000)

def upPanelCmds (i : Nat) : List Nat :=
  match Nat.ble 128 i with
  | true =>
      match Nat.ble 192 i with
      | true =>
          match Nat.ble 224 i with
          | true =>
              match Nat.ble 240 i with
              | true =>
                  match Nat.ble 248 i with
                  | true =>
                      match Nat.ble 252 i with
                      | true =>
                          match Nat.ble 254 i with
                          | true =>
                              match Nat.ble 255 i with
                              | true =>
                                  upCmds_255
                              | false =>
                                  upCmds_254
                          | false =>
                              match Nat.ble 253 i with
                              | true =>
                                  upCmds_253
                              | false =>
                                  upCmds_252
                      | false =>
                          match Nat.ble 250 i with
                          | true =>
                              match Nat.ble 251 i with
                              | true =>
                                  upCmds_251
                              | false =>
                                  upCmds_250
                          | false =>
                              match Nat.ble 249 i with
                              | true =>
                                  upCmds_249
                              | false =>
                                  upCmds_248
                  | false =>
                      match Nat.ble 244 i with
                      | true =>
                          match Nat.ble 246 i with
                          | true =>
                              match Nat.ble 247 i with
                              | true =>
                                  upCmds_247
                              | false =>
                                  upCmds_246
                          | false =>
                              match Nat.ble 245 i with
                              | true =>
                                  upCmds_245
                              | false =>
                                  upCmds_244
                      | false =>
                          match Nat.ble 242 i with
                          | true =>
                              match Nat.ble 243 i with
                              | true =>
                                  upCmds_243
                              | false =>
                                  upCmds_242
                          | false =>
                              match Nat.ble 241 i with
                              | true =>
                                  upCmds_241
                              | false =>
                                  upCmds_240
              | false =>
                  match Nat.ble 232 i with
                  | true =>
                      match Nat.ble 236 i with
                      | true =>
                          match Nat.ble 238 i with
                          | true =>
                              match Nat.ble 239 i with
                              | true =>
                                  upCmds_239
                              | false =>
                                  upCmds_238
                          | false =>
                              match Nat.ble 237 i with
                              | true =>
                                  upCmds_237
                              | false =>
                                  upCmds_236
                      | false =>
                          match Nat.ble 234 i with
                          | true =>
                              match Nat.ble 235 i with
                              | true =>
                                  upCmds_235
                              | false =>
                                  upCmds_234
                          | false =>
                              match Nat.ble 233 i with
                              | true =>
                                  upCmds_233
                              | false =>
                                  upCmds_232
                  | false =>
                      match Nat.ble 228 i with
                      | true =>
                          match Nat.ble 230 i with
                          | true =>
                              match Nat.ble 231 i with
                              | true =>
                                  upCmds_231
                              | false =>
                                  upCmds_230
                          | false =>
                              match Nat.ble 229 i with
                              | true =>
                                  upCmds_229
                              | false =>
                                  upCmds_228
                      | false =>
                          match Nat.ble 226 i with
                          | true =>
                              match Nat.ble 227 i with
                              | true =>
                                  upCmds_227
                              | false =>
                                  upCmds_226
                          | false =>
                              match Nat.ble 225 i with
                              | true =>
                                  upCmds_225
                              | false =>
                                  upCmds_224
          | false =>
              match Nat.ble 208 i with
              | true =>
                  match Nat.ble 216 i with
                  | true =>
                      match Nat.ble 220 i with
                      | true =>
                          match Nat.ble 222 i with
                          | true =>
                              match Nat.ble 223 i with
                              | true =>
                                  upCmds_223
                              | false =>
                                  upCmds_222
                          | false =>
                              match Nat.ble 221 i with
                              | true =>
                                  upCmds_221
                              | false =>
                                  upCmds_220
                      | false =>
                          match Nat.ble 218 i with
                          | true =>
                              match Nat.ble 219 i with
                              | true =>
                                  upCmds_219
                              | false =>
                                  upCmds_218
                          | false =>
                              match Nat.ble 217 i with
                              | true =>
                                  upCmds_217
                              | false =>
                                  upCmds_216
                  | false =>
                      match Nat.ble 212 i with
                      | true =>
                          match Nat.ble 214 i with
                          | true =>
                              match Nat.ble 215 i with
                              | true =>
                                  upCmds_215
                              | false =>
                                  upCmds_214
                          | false =>
                              match Nat.ble 213 i with
                              | true =>
                                  upCmds_213
                              | false =>
                                  upCmds_212
                      | false =>
                          match Nat.ble 210 i with
                          | true =>
                              match Nat.ble 211 i with
                              | true =>
                                  upCmds_211
                              | false =>
                                  upCmds_210
                          | false =>
                              match Nat.ble 209 i with
                              | true =>
                                  upCmds_209
                              | false =>
                                  upCmds_208
              | false =>
                  match Nat.ble 200 i with
                  | true =>
                      match Nat.ble 204 i with
                      | true =>
                          match Nat.ble 206 i with
                          | true =>
                              match Nat.ble 207 i with
                              | true =>
                                  upCmds_207
                              | false =>
                                  upCmds_206
                          | false =>
                              match Nat.ble 205 i with
                              | true =>
                                  upCmds_205
                              | false =>
                                  upCmds_204
                      | false =>
                          match Nat.ble 202 i with
                          | true =>
                              match Nat.ble 203 i with
                              | true =>
                                  upCmds_203
                              | false =>
                                  upCmds_202
                          | false =>
                              match Nat.ble 201 i with
                              | true =>
                                  upCmds_201
                              | false =>
                                  upCmds_200
                  | false =>
                      match Nat.ble 196 i with
                      | true =>
                          match Nat.ble 198 i with
                          | true =>
                              match Nat.ble 199 i with
                              | true =>
                                  upCmds_199
                              | false =>
                                  upCmds_198
                          | false =>
                              match Nat.ble 197 i with
                              | true =>
                                  upCmds_197
                              | false =>
                                  upCmds_196
                      | false =>
                          match Nat.ble 194 i with
                          | true =>
                              match Nat.ble 195 i with
                              | true =>
                                  upCmds_195
                              | false =>
                                  upCmds_194
                          | false =>
                              match Nat.ble 193 i with
                              | true =>
                                  upCmds_193
                              | false =>
                                  upCmds_192
      | false =>
          match Nat.ble 160 i with
          | true =>
              match Nat.ble 176 i with
              | true =>
                  match Nat.ble 184 i with
                  | true =>
                      match Nat.ble 188 i with
                      | true =>
                          match Nat.ble 190 i with
                          | true =>
                              match Nat.ble 191 i with
                              | true =>
                                  upCmds_191
                              | false =>
                                  upCmds_190
                          | false =>
                              match Nat.ble 189 i with
                              | true =>
                                  upCmds_189
                              | false =>
                                  upCmds_188
                      | false =>
                          match Nat.ble 186 i with
                          | true =>
                              match Nat.ble 187 i with
                              | true =>
                                  upCmds_187
                              | false =>
                                  upCmds_186
                          | false =>
                              match Nat.ble 185 i with
                              | true =>
                                  upCmds_185
                              | false =>
                                  upCmds_184
                  | false =>
                      match Nat.ble 180 i with
                      | true =>
                          match Nat.ble 182 i with
                          | true =>
                              match Nat.ble 183 i with
                              | true =>
                                  upCmds_183
                              | false =>
                                  upCmds_182
                          | false =>
                              match Nat.ble 181 i with
                              | true =>
                                  upCmds_181
                              | false =>
                                  upCmds_180
                      | false =>
                          match Nat.ble 178 i with
                          | true =>
                              match Nat.ble 179 i with
                              | true =>
                                  upCmds_179
                              | false =>
                                  upCmds_178
                          | false =>
                              match Nat.ble 177 i with
                              | true =>
                                  upCmds_177
                              | false =>
                                  upCmds_176
              | false =>
                  match Nat.ble 168 i with
                  | true =>
                      match Nat.ble 172 i with
                      | true =>
                          match Nat.ble 174 i with
                          | true =>
                              match Nat.ble 175 i with
                              | true =>
                                  upCmds_175
                              | false =>
                                  upCmds_174
                          | false =>
                              match Nat.ble 173 i with
                              | true =>
                                  upCmds_173
                              | false =>
                                  upCmds_172
                      | false =>
                          match Nat.ble 170 i with
                          | true =>
                              match Nat.ble 171 i with
                              | true =>
                                  upCmds_171
                              | false =>
                                  upCmds_170
                          | false =>
                              match Nat.ble 169 i with
                              | true =>
                                  upCmds_169
                              | false =>
                                  upCmds_168
                  | false =>
                      match Nat.ble 164 i with
                      | true =>
                          match Nat.ble 166 i with
                          | true =>
                              match Nat.ble 167 i with
                              | true =>
                                  upCmds_167
                              | false =>
                                  upCmds_166
                          | false =>
                              match Nat.ble 165 i with
                              | true =>
                                  upCmds_165
                              | false =>
                                  upCmds_164
                      | false =>
                          match Nat.ble 162 i with
                          | true =>
                              match Nat.ble 163 i with
                              | true =>
                                  upCmds_163
                              | false =>
                                  upCmds_162
                          | false =>
                              match Nat.ble 161 i with
                              | true =>
                                  upCmds_161
                              | false =>
                                  upCmds_160
          | false =>
              match Nat.ble 144 i with
              | true =>
                  match Nat.ble 152 i with
                  | true =>
                      match Nat.ble 156 i with
                      | true =>
                          match Nat.ble 158 i with
                          | true =>
                              match Nat.ble 159 i with
                              | true =>
                                  upCmds_159
                              | false =>
                                  upCmds_158
                          | false =>
                              match Nat.ble 157 i with
                              | true =>
                                  upCmds_157
                              | false =>
                                  upCmds_156
                      | false =>
                          match Nat.ble 154 i with
                          | true =>
                              match Nat.ble 155 i with
                              | true =>
                                  upCmds_155
                              | false =>
                                  upCmds_154
                          | false =>
                              match Nat.ble 153 i with
                              | true =>
                                  upCmds_153
                              | false =>
                                  upCmds_152
                  | false =>
                      match Nat.ble 148 i with
                      | true =>
                          match Nat.ble 150 i with
                          | true =>
                              match Nat.ble 151 i with
                              | true =>
                                  upCmds_151
                              | false =>
                                  upCmds_150
                          | false =>
                              match Nat.ble 149 i with
                              | true =>
                                  upCmds_149
                              | false =>
                                  upCmds_148
                      | false =>
                          match Nat.ble 146 i with
                          | true =>
                              match Nat.ble 147 i with
                              | true =>
                                  upCmds_147
                              | false =>
                                  upCmds_146
                          | false =>
                              match Nat.ble 145 i with
                              | true =>
                                  upCmds_145
                              | false =>
                                  upCmds_144
              | false =>
                  match Nat.ble 136 i with
                  | true =>
                      match Nat.ble 140 i with
                      | true =>
                          match Nat.ble 142 i with
                          | true =>
                              match Nat.ble 143 i with
                              | true =>
                                  upCmds_143
                              | false =>
                                  upCmds_142
                          | false =>
                              match Nat.ble 141 i with
                              | true =>
                                  upCmds_141
                              | false =>
                                  upCmds_140
                      | false =>
                          match Nat.ble 138 i with
                          | true =>
                              match Nat.ble 139 i with
                              | true =>
                                  upCmds_139
                              | false =>
                                  upCmds_138
                          | false =>
                              match Nat.ble 137 i with
                              | true =>
                                  upCmds_137
                              | false =>
                                  upCmds_136
                  | false =>
                      match Nat.ble 132 i with
                      | true =>
                          match Nat.ble 134 i with
                          | true =>
                              match Nat.ble 135 i with
                              | true =>
                                  upCmds_135
                              | false =>
                                  upCmds_134
                          | false =>
                              match Nat.ble 133 i with
                              | true =>
                                  upCmds_133
                              | false =>
                                  upCmds_132
                      | false =>
                          match Nat.ble 130 i with
                          | true =>
                              match Nat.ble 131 i with
                              | true =>
                                  upCmds_131
                              | false =>
                                  upCmds_130
                          | false =>
                              match Nat.ble 129 i with
                              | true =>
                                  upCmds_129
                              | false =>
                                  upCmds_128
  | false =>
      match Nat.ble 64 i with
      | true =>
          match Nat.ble 96 i with
          | true =>
              match Nat.ble 112 i with
              | true =>
                  match Nat.ble 120 i with
                  | true =>
                      match Nat.ble 124 i with
                      | true =>
                          match Nat.ble 126 i with
                          | true =>
                              match Nat.ble 127 i with
                              | true =>
                                  upCmds_127
                              | false =>
                                  upCmds_126
                          | false =>
                              match Nat.ble 125 i with
                              | true =>
                                  upCmds_125
                              | false =>
                                  upCmds_124
                      | false =>
                          match Nat.ble 122 i with
                          | true =>
                              match Nat.ble 123 i with
                              | true =>
                                  upCmds_123
                              | false =>
                                  upCmds_122
                          | false =>
                              match Nat.ble 121 i with
                              | true =>
                                  upCmds_121
                              | false =>
                                  upCmds_120
                  | false =>
                      match Nat.ble 116 i with
                      | true =>
                          match Nat.ble 118 i with
                          | true =>
                              match Nat.ble 119 i with
                              | true =>
                                  upCmds_119
                              | false =>
                                  upCmds_118
                          | false =>
                              match Nat.ble 117 i with
                              | true =>
                                  upCmds_117
                              | false =>
                                  upCmds_116
                      | false =>
                          match Nat.ble 114 i with
                          | true =>
                              match Nat.ble 115 i with
                              | true =>
                                  upCmds_115
                              | false =>
                                  upCmds_114
                          | false =>
                              match Nat.ble 113 i with
                              | true =>
                                  upCmds_113
                              | false =>
                                  upCmds_112
              | false =>
                  match Nat.ble 104 i with
                  | true =>
                      match Nat.ble 108 i with
                      | true =>
                          match Nat.ble 110 i with
                          | true =>
                              match Nat.ble 111 i with
                              | true =>
                                  upCmds_111
                              | false =>
                                  upCmds_110
                          | false =>
                              match Nat.ble 109 i with
                              | true =>
                                  upCmds_109
                              | false =>
                                  upCmds_108
                      | false =>
                          match Nat.ble 106 i with
                          | true =>
                              match Nat.ble 107 i with
                              | true =>
                                  upCmds_107
                              | false =>
                                  upCmds_106
                          | false =>
                              match Nat.ble 105 i with
                              | true =>
                                  upCmds_105
                              | false =>
                                  upCmds_104
                  | false =>
                      match Nat.ble 100 i with
                      | true =>
                          match Nat.ble 102 i with
                          | true =>
                              match Nat.ble 103 i with
                              | true =>
                                  upCmds_103
                              | false =>
                                  upCmds_102
                          | false =>
                              match Nat.ble 101 i with
                              | true =>
                                  upCmds_101
                              | false =>
                                  upCmds_100
                      | false =>
                          match Nat.ble 98 i with
                          | true =>
                              match Nat.ble 99 i with
                              | true =>
                                  upCmds_099
                              | false =>
                                  upCmds_098
                          | false =>
                              match Nat.ble 97 i with
                              | true =>
                                  upCmds_097
                              | false =>
                                  upCmds_096
          | false =>
              match Nat.ble 80 i with
              | true =>
                  match Nat.ble 88 i with
                  | true =>
                      match Nat.ble 92 i with
                      | true =>
                          match Nat.ble 94 i with
                          | true =>
                              match Nat.ble 95 i with
                              | true =>
                                  upCmds_095
                              | false =>
                                  upCmds_094
                          | false =>
                              match Nat.ble 93 i with
                              | true =>
                                  upCmds_093
                              | false =>
                                  upCmds_092
                      | false =>
                          match Nat.ble 90 i with
                          | true =>
                              match Nat.ble 91 i with
                              | true =>
                                  upCmds_091
                              | false =>
                                  upCmds_090
                          | false =>
                              match Nat.ble 89 i with
                              | true =>
                                  upCmds_089
                              | false =>
                                  upCmds_088
                  | false =>
                      match Nat.ble 84 i with
                      | true =>
                          match Nat.ble 86 i with
                          | true =>
                              match Nat.ble 87 i with
                              | true =>
                                  upCmds_087
                              | false =>
                                  upCmds_086
                          | false =>
                              match Nat.ble 85 i with
                              | true =>
                                  upCmds_085
                              | false =>
                                  upCmds_084
                      | false =>
                          match Nat.ble 82 i with
                          | true =>
                              match Nat.ble 83 i with
                              | true =>
                                  upCmds_083
                              | false =>
                                  upCmds_082
                          | false =>
                              match Nat.ble 81 i with
                              | true =>
                                  upCmds_081
                              | false =>
                                  upCmds_080
              | false =>
                  match Nat.ble 72 i with
                  | true =>
                      match Nat.ble 76 i with
                      | true =>
                          match Nat.ble 78 i with
                          | true =>
                              match Nat.ble 79 i with
                              | true =>
                                  upCmds_079
                              | false =>
                                  upCmds_078
                          | false =>
                              match Nat.ble 77 i with
                              | true =>
                                  upCmds_077
                              | false =>
                                  upCmds_076
                      | false =>
                          match Nat.ble 74 i with
                          | true =>
                              match Nat.ble 75 i with
                              | true =>
                                  upCmds_075
                              | false =>
                                  upCmds_074
                          | false =>
                              match Nat.ble 73 i with
                              | true =>
                                  upCmds_073
                              | false =>
                                  upCmds_072
                  | false =>
                      match Nat.ble 68 i with
                      | true =>
                          match Nat.ble 70 i with
                          | true =>
                              match Nat.ble 71 i with
                              | true =>
                                  upCmds_071
                              | false =>
                                  upCmds_070
                          | false =>
                              match Nat.ble 69 i with
                              | true =>
                                  upCmds_069
                              | false =>
                                  upCmds_068
                      | false =>
                          match Nat.ble 66 i with
                          | true =>
                              match Nat.ble 67 i with
                              | true =>
                                  upCmds_067
                              | false =>
                                  upCmds_066
                          | false =>
                              match Nat.ble 65 i with
                              | true =>
                                  upCmds_065
                              | false =>
                                  upCmds_064
      | false =>
          match Nat.ble 32 i with
          | true =>
              match Nat.ble 48 i with
              | true =>
                  match Nat.ble 56 i with
                  | true =>
                      match Nat.ble 60 i with
                      | true =>
                          match Nat.ble 62 i with
                          | true =>
                              match Nat.ble 63 i with
                              | true =>
                                  upCmds_063
                              | false =>
                                  upCmds_062
                          | false =>
                              match Nat.ble 61 i with
                              | true =>
                                  upCmds_061
                              | false =>
                                  upCmds_060
                      | false =>
                          match Nat.ble 58 i with
                          | true =>
                              match Nat.ble 59 i with
                              | true =>
                                  upCmds_059
                              | false =>
                                  upCmds_058
                          | false =>
                              match Nat.ble 57 i with
                              | true =>
                                  upCmds_057
                              | false =>
                                  upCmds_056
                  | false =>
                      match Nat.ble 52 i with
                      | true =>
                          match Nat.ble 54 i with
                          | true =>
                              match Nat.ble 55 i with
                              | true =>
                                  upCmds_055
                              | false =>
                                  upCmds_054
                          | false =>
                              match Nat.ble 53 i with
                              | true =>
                                  upCmds_053
                              | false =>
                                  upCmds_052
                      | false =>
                          match Nat.ble 50 i with
                          | true =>
                              match Nat.ble 51 i with
                              | true =>
                                  upCmds_051
                              | false =>
                                  upCmds_050
                          | false =>
                              match Nat.ble 49 i with
                              | true =>
                                  upCmds_049
                              | false =>
                                  upCmds_048
              | false =>
                  match Nat.ble 40 i with
                  | true =>
                      match Nat.ble 44 i with
                      | true =>
                          match Nat.ble 46 i with
                          | true =>
                              match Nat.ble 47 i with
                              | true =>
                                  upCmds_047
                              | false =>
                                  upCmds_046
                          | false =>
                              match Nat.ble 45 i with
                              | true =>
                                  upCmds_045
                              | false =>
                                  upCmds_044
                      | false =>
                          match Nat.ble 42 i with
                          | true =>
                              match Nat.ble 43 i with
                              | true =>
                                  upCmds_043
                              | false =>
                                  upCmds_042
                          | false =>
                              match Nat.ble 41 i with
                              | true =>
                                  upCmds_041
                              | false =>
                                  upCmds_040
                  | false =>
                      match Nat.ble 36 i with
                      | true =>
                          match Nat.ble 38 i with
                          | true =>
                              match Nat.ble 39 i with
                              | true =>
                                  upCmds_039
                              | false =>
                                  upCmds_038
                          | false =>
                              match Nat.ble 37 i with
                              | true =>
                                  upCmds_037
                              | false =>
                                  upCmds_036
                      | false =>
                          match Nat.ble 34 i with
                          | true =>
                              match Nat.ble 35 i with
                              | true =>
                                  upCmds_035
                              | false =>
                                  upCmds_034
                          | false =>
                              match Nat.ble 33 i with
                              | true =>
                                  upCmds_033
                              | false =>
                                  upCmds_032
          | false =>
              match Nat.ble 16 i with
              | true =>
                  match Nat.ble 24 i with
                  | true =>
                      match Nat.ble 28 i with
                      | true =>
                          match Nat.ble 30 i with
                          | true =>
                              match Nat.ble 31 i with
                              | true =>
                                  upCmds_031
                              | false =>
                                  upCmds_030
                          | false =>
                              match Nat.ble 29 i with
                              | true =>
                                  upCmds_029
                              | false =>
                                  upCmds_028
                      | false =>
                          match Nat.ble 26 i with
                          | true =>
                              match Nat.ble 27 i with
                              | true =>
                                  upCmds_027
                              | false =>
                                  upCmds_026
                          | false =>
                              match Nat.ble 25 i with
                              | true =>
                                  upCmds_025
                              | false =>
                                  upCmds_024
                  | false =>
                      match Nat.ble 20 i with
                      | true =>
                          match Nat.ble 22 i with
                          | true =>
                              match Nat.ble 23 i with
                              | true =>
                                  upCmds_023
                              | false =>
                                  upCmds_022
                          | false =>
                              match Nat.ble 21 i with
                              | true =>
                                  upCmds_021
                              | false =>
                                  upCmds_020
                      | false =>
                          match Nat.ble 18 i with
                          | true =>
                              match Nat.ble 19 i with
                              | true =>
                                  upCmds_019
                              | false =>
                                  upCmds_018
                          | false =>
                              match Nat.ble 17 i with
                              | true =>
                                  upCmds_017
                              | false =>
                                  upCmds_016
              | false =>
                  match Nat.ble 8 i with
                  | true =>
                      match Nat.ble 12 i with
                      | true =>
                          match Nat.ble 14 i with
                          | true =>
                              match Nat.ble 15 i with
                              | true =>
                                  upCmds_015
                              | false =>
                                  upCmds_014
                          | false =>
                              match Nat.ble 13 i with
                              | true =>
                                  upCmds_013
                              | false =>
                                  upCmds_012
                      | false =>
                          match Nat.ble 10 i with
                          | true =>
                              match Nat.ble 11 i with
                              | true =>
                                  upCmds_011
                              | false =>
                                  upCmds_010
                          | false =>
                              match Nat.ble 9 i with
                              | true =>
                                  upCmds_009
                              | false =>
                                  upCmds_008
                  | false =>
                      match Nat.ble 4 i with
                      | true =>
                          match Nat.ble 6 i with
                          | true =>
                              match Nat.ble 7 i with
                              | true =>
                                  upCmds_007
                              | false =>
                                  upCmds_006
                          | false =>
                              match Nat.ble 5 i with
                              | true =>
                                  upCmds_005
                              | false =>
                                  upCmds_004
                      | false =>
                          match Nat.ble 2 i with
                          | true =>
                              match Nat.ble 3 i with
                              | true =>
                                  upCmds_003
                              | false =>
                                  upCmds_002
                          | false =>
                              match Nat.ble 1 i with
                              | true =>
                                  upCmds_001
                              | false =>
                                  upCmds_000

def rootUpperState : UpperPanelState :=
  (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys)

def checkUpPanelTile : Nat → Bool
  | 0 => true
  | n + 1 =>
    let st := upPanelState n
    let okLen := decide ((upPanelPath n).length ≤ 30)
    let okTile :=
      if n == 255 then decide (st.1 + st.2.1 = getKnot N_SEGS)
      else decide (st.1 + st.2.1 = (upPanelState (n + 1)).1 - (upPanelState (n + 1)).2.1)
    okLen && okTile && checkUpPanelTile n

theorem upPanel_tile_ok : checkUpPanelTile N_UP_PANELS = true := by decide +kernel
theorem upPanel_start_ok : (upPanelState 0).1 - (upPanelState 0).2.1 = getKnot 0 := by decide +kernel

theorem upPanel_desc (i : ℕ) (hi : i < N_UP_PANELS) :
    followUpperPanelPath getTree rootUpperState (upPanelPath i) = upPanelState i := by
  have hN : N_UP_PANELS = 256 := rfl
  by_cases hm : i < 128
  · by_cases hm : i < 64
    · by_cases hm : i < 32
      · by_cases hm : i < 16
        · by_cases hm : i < 8
          · by_cases hm : i < 4
            · by_cases hm : i < 2
              · by_cases hm : i < 1
                · have hiEq : i = 0 := by omega
                  subst hiEq; exact upPath_000_eq
                · have hiEq : i = 1 := by omega
                  subst hiEq; exact upPath_001_eq
              · by_cases hm : i < 3
                · have hiEq : i = 2 := by omega
                  subst hiEq; exact upPath_002_eq
                · have hiEq : i = 3 := by omega
                  subst hiEq; exact upPath_003_eq
            · by_cases hm : i < 6
              · by_cases hm : i < 5
                · have hiEq : i = 4 := by omega
                  subst hiEq; exact upPath_004_eq
                · have hiEq : i = 5 := by omega
                  subst hiEq; exact upPath_005_eq
              · by_cases hm : i < 7
                · have hiEq : i = 6 := by omega
                  subst hiEq; exact upPath_006_eq
                · have hiEq : i = 7 := by omega
                  subst hiEq; exact upPath_007_eq
          · by_cases hm : i < 12
            · by_cases hm : i < 10
              · by_cases hm : i < 9
                · have hiEq : i = 8 := by omega
                  subst hiEq; exact upPath_008_eq
                · have hiEq : i = 9 := by omega
                  subst hiEq; exact upPath_009_eq
              · by_cases hm : i < 11
                · have hiEq : i = 10 := by omega
                  subst hiEq; exact upPath_010_eq
                · have hiEq : i = 11 := by omega
                  subst hiEq; exact upPath_011_eq
            · by_cases hm : i < 14
              · by_cases hm : i < 13
                · have hiEq : i = 12 := by omega
                  subst hiEq; exact upPath_012_eq
                · have hiEq : i = 13 := by omega
                  subst hiEq; exact upPath_013_eq
              · by_cases hm : i < 15
                · have hiEq : i = 14 := by omega
                  subst hiEq; exact upPath_014_eq
                · have hiEq : i = 15 := by omega
                  subst hiEq; exact upPath_015_eq
        · by_cases hm : i < 24
          · by_cases hm : i < 20
            · by_cases hm : i < 18
              · by_cases hm : i < 17
                · have hiEq : i = 16 := by omega
                  subst hiEq; exact upPath_016_eq
                · have hiEq : i = 17 := by omega
                  subst hiEq; exact upPath_017_eq
              · by_cases hm : i < 19
                · have hiEq : i = 18 := by omega
                  subst hiEq; exact upPath_018_eq
                · have hiEq : i = 19 := by omega
                  subst hiEq; exact upPath_019_eq
            · by_cases hm : i < 22
              · by_cases hm : i < 21
                · have hiEq : i = 20 := by omega
                  subst hiEq; exact upPath_020_eq
                · have hiEq : i = 21 := by omega
                  subst hiEq; exact upPath_021_eq
              · by_cases hm : i < 23
                · have hiEq : i = 22 := by omega
                  subst hiEq; exact upPath_022_eq
                · have hiEq : i = 23 := by omega
                  subst hiEq; exact upPath_023_eq
          · by_cases hm : i < 28
            · by_cases hm : i < 26
              · by_cases hm : i < 25
                · have hiEq : i = 24 := by omega
                  subst hiEq; exact upPath_024_eq
                · have hiEq : i = 25 := by omega
                  subst hiEq; exact upPath_025_eq
              · by_cases hm : i < 27
                · have hiEq : i = 26 := by omega
                  subst hiEq; exact upPath_026_eq
                · have hiEq : i = 27 := by omega
                  subst hiEq; exact upPath_027_eq
            · by_cases hm : i < 30
              · by_cases hm : i < 29
                · have hiEq : i = 28 := by omega
                  subst hiEq; exact upPath_028_eq
                · have hiEq : i = 29 := by omega
                  subst hiEq; exact upPath_029_eq
              · by_cases hm : i < 31
                · have hiEq : i = 30 := by omega
                  subst hiEq; exact upPath_030_eq
                · have hiEq : i = 31 := by omega
                  subst hiEq; exact upPath_031_eq
      · by_cases hm : i < 48
        · by_cases hm : i < 40
          · by_cases hm : i < 36
            · by_cases hm : i < 34
              · by_cases hm : i < 33
                · have hiEq : i = 32 := by omega
                  subst hiEq; exact upPath_032_eq
                · have hiEq : i = 33 := by omega
                  subst hiEq; exact upPath_033_eq
              · by_cases hm : i < 35
                · have hiEq : i = 34 := by omega
                  subst hiEq; exact upPath_034_eq
                · have hiEq : i = 35 := by omega
                  subst hiEq; exact upPath_035_eq
            · by_cases hm : i < 38
              · by_cases hm : i < 37
                · have hiEq : i = 36 := by omega
                  subst hiEq; exact upPath_036_eq
                · have hiEq : i = 37 := by omega
                  subst hiEq; exact upPath_037_eq
              · by_cases hm : i < 39
                · have hiEq : i = 38 := by omega
                  subst hiEq; exact upPath_038_eq
                · have hiEq : i = 39 := by omega
                  subst hiEq; exact upPath_039_eq
          · by_cases hm : i < 44
            · by_cases hm : i < 42
              · by_cases hm : i < 41
                · have hiEq : i = 40 := by omega
                  subst hiEq; exact upPath_040_eq
                · have hiEq : i = 41 := by omega
                  subst hiEq; exact upPath_041_eq
              · by_cases hm : i < 43
                · have hiEq : i = 42 := by omega
                  subst hiEq; exact upPath_042_eq
                · have hiEq : i = 43 := by omega
                  subst hiEq; exact upPath_043_eq
            · by_cases hm : i < 46
              · by_cases hm : i < 45
                · have hiEq : i = 44 := by omega
                  subst hiEq; exact upPath_044_eq
                · have hiEq : i = 45 := by omega
                  subst hiEq; exact upPath_045_eq
              · by_cases hm : i < 47
                · have hiEq : i = 46 := by omega
                  subst hiEq; exact upPath_046_eq
                · have hiEq : i = 47 := by omega
                  subst hiEq; exact upPath_047_eq
        · by_cases hm : i < 56
          · by_cases hm : i < 52
            · by_cases hm : i < 50
              · by_cases hm : i < 49
                · have hiEq : i = 48 := by omega
                  subst hiEq; exact upPath_048_eq
                · have hiEq : i = 49 := by omega
                  subst hiEq; exact upPath_049_eq
              · by_cases hm : i < 51
                · have hiEq : i = 50 := by omega
                  subst hiEq; exact upPath_050_eq
                · have hiEq : i = 51 := by omega
                  subst hiEq; exact upPath_051_eq
            · by_cases hm : i < 54
              · by_cases hm : i < 53
                · have hiEq : i = 52 := by omega
                  subst hiEq; exact upPath_052_eq
                · have hiEq : i = 53 := by omega
                  subst hiEq; exact upPath_053_eq
              · by_cases hm : i < 55
                · have hiEq : i = 54 := by omega
                  subst hiEq; exact upPath_054_eq
                · have hiEq : i = 55 := by omega
                  subst hiEq; exact upPath_055_eq
          · by_cases hm : i < 60
            · by_cases hm : i < 58
              · by_cases hm : i < 57
                · have hiEq : i = 56 := by omega
                  subst hiEq; exact upPath_056_eq
                · have hiEq : i = 57 := by omega
                  subst hiEq; exact upPath_057_eq
              · by_cases hm : i < 59
                · have hiEq : i = 58 := by omega
                  subst hiEq; exact upPath_058_eq
                · have hiEq : i = 59 := by omega
                  subst hiEq; exact upPath_059_eq
            · by_cases hm : i < 62
              · by_cases hm : i < 61
                · have hiEq : i = 60 := by omega
                  subst hiEq; exact upPath_060_eq
                · have hiEq : i = 61 := by omega
                  subst hiEq; exact upPath_061_eq
              · by_cases hm : i < 63
                · have hiEq : i = 62 := by omega
                  subst hiEq; exact upPath_062_eq
                · have hiEq : i = 63 := by omega
                  subst hiEq; exact upPath_063_eq
    · by_cases hm : i < 96
      · by_cases hm : i < 80
        · by_cases hm : i < 72
          · by_cases hm : i < 68
            · by_cases hm : i < 66
              · by_cases hm : i < 65
                · have hiEq : i = 64 := by omega
                  subst hiEq; exact upPath_064_eq
                · have hiEq : i = 65 := by omega
                  subst hiEq; exact upPath_065_eq
              · by_cases hm : i < 67
                · have hiEq : i = 66 := by omega
                  subst hiEq; exact upPath_066_eq
                · have hiEq : i = 67 := by omega
                  subst hiEq; exact upPath_067_eq
            · by_cases hm : i < 70
              · by_cases hm : i < 69
                · have hiEq : i = 68 := by omega
                  subst hiEq; exact upPath_068_eq
                · have hiEq : i = 69 := by omega
                  subst hiEq; exact upPath_069_eq
              · by_cases hm : i < 71
                · have hiEq : i = 70 := by omega
                  subst hiEq; exact upPath_070_eq
                · have hiEq : i = 71 := by omega
                  subst hiEq; exact upPath_071_eq
          · by_cases hm : i < 76
            · by_cases hm : i < 74
              · by_cases hm : i < 73
                · have hiEq : i = 72 := by omega
                  subst hiEq; exact upPath_072_eq
                · have hiEq : i = 73 := by omega
                  subst hiEq; exact upPath_073_eq
              · by_cases hm : i < 75
                · have hiEq : i = 74 := by omega
                  subst hiEq; exact upPath_074_eq
                · have hiEq : i = 75 := by omega
                  subst hiEq; exact upPath_075_eq
            · by_cases hm : i < 78
              · by_cases hm : i < 77
                · have hiEq : i = 76 := by omega
                  subst hiEq; exact upPath_076_eq
                · have hiEq : i = 77 := by omega
                  subst hiEq; exact upPath_077_eq
              · by_cases hm : i < 79
                · have hiEq : i = 78 := by omega
                  subst hiEq; exact upPath_078_eq
                · have hiEq : i = 79 := by omega
                  subst hiEq; exact upPath_079_eq
        · by_cases hm : i < 88
          · by_cases hm : i < 84
            · by_cases hm : i < 82
              · by_cases hm : i < 81
                · have hiEq : i = 80 := by omega
                  subst hiEq; exact upPath_080_eq
                · have hiEq : i = 81 := by omega
                  subst hiEq; exact upPath_081_eq
              · by_cases hm : i < 83
                · have hiEq : i = 82 := by omega
                  subst hiEq; exact upPath_082_eq
                · have hiEq : i = 83 := by omega
                  subst hiEq; exact upPath_083_eq
            · by_cases hm : i < 86
              · by_cases hm : i < 85
                · have hiEq : i = 84 := by omega
                  subst hiEq; exact upPath_084_eq
                · have hiEq : i = 85 := by omega
                  subst hiEq; exact upPath_085_eq
              · by_cases hm : i < 87
                · have hiEq : i = 86 := by omega
                  subst hiEq; exact upPath_086_eq
                · have hiEq : i = 87 := by omega
                  subst hiEq; exact upPath_087_eq
          · by_cases hm : i < 92
            · by_cases hm : i < 90
              · by_cases hm : i < 89
                · have hiEq : i = 88 := by omega
                  subst hiEq; exact upPath_088_eq
                · have hiEq : i = 89 := by omega
                  subst hiEq; exact upPath_089_eq
              · by_cases hm : i < 91
                · have hiEq : i = 90 := by omega
                  subst hiEq; exact upPath_090_eq
                · have hiEq : i = 91 := by omega
                  subst hiEq; exact upPath_091_eq
            · by_cases hm : i < 94
              · by_cases hm : i < 93
                · have hiEq : i = 92 := by omega
                  subst hiEq; exact upPath_092_eq
                · have hiEq : i = 93 := by omega
                  subst hiEq; exact upPath_093_eq
              · by_cases hm : i < 95
                · have hiEq : i = 94 := by omega
                  subst hiEq; exact upPath_094_eq
                · have hiEq : i = 95 := by omega
                  subst hiEq; exact upPath_095_eq
      · by_cases hm : i < 112
        · by_cases hm : i < 104
          · by_cases hm : i < 100
            · by_cases hm : i < 98
              · by_cases hm : i < 97
                · have hiEq : i = 96 := by omega
                  subst hiEq; exact upPath_096_eq
                · have hiEq : i = 97 := by omega
                  subst hiEq; exact upPath_097_eq
              · by_cases hm : i < 99
                · have hiEq : i = 98 := by omega
                  subst hiEq; exact upPath_098_eq
                · have hiEq : i = 99 := by omega
                  subst hiEq; exact upPath_099_eq
            · by_cases hm : i < 102
              · by_cases hm : i < 101
                · have hiEq : i = 100 := by omega
                  subst hiEq; exact upPath_100_eq
                · have hiEq : i = 101 := by omega
                  subst hiEq; exact upPath_101_eq
              · by_cases hm : i < 103
                · have hiEq : i = 102 := by omega
                  subst hiEq; exact upPath_102_eq
                · have hiEq : i = 103 := by omega
                  subst hiEq; exact upPath_103_eq
          · by_cases hm : i < 108
            · by_cases hm : i < 106
              · by_cases hm : i < 105
                · have hiEq : i = 104 := by omega
                  subst hiEq; exact upPath_104_eq
                · have hiEq : i = 105 := by omega
                  subst hiEq; exact upPath_105_eq
              · by_cases hm : i < 107
                · have hiEq : i = 106 := by omega
                  subst hiEq; exact upPath_106_eq
                · have hiEq : i = 107 := by omega
                  subst hiEq; exact upPath_107_eq
            · by_cases hm : i < 110
              · by_cases hm : i < 109
                · have hiEq : i = 108 := by omega
                  subst hiEq; exact upPath_108_eq
                · have hiEq : i = 109 := by omega
                  subst hiEq; exact upPath_109_eq
              · by_cases hm : i < 111
                · have hiEq : i = 110 := by omega
                  subst hiEq; exact upPath_110_eq
                · have hiEq : i = 111 := by omega
                  subst hiEq; exact upPath_111_eq
        · by_cases hm : i < 120
          · by_cases hm : i < 116
            · by_cases hm : i < 114
              · by_cases hm : i < 113
                · have hiEq : i = 112 := by omega
                  subst hiEq; exact upPath_112_eq
                · have hiEq : i = 113 := by omega
                  subst hiEq; exact upPath_113_eq
              · by_cases hm : i < 115
                · have hiEq : i = 114 := by omega
                  subst hiEq; exact upPath_114_eq
                · have hiEq : i = 115 := by omega
                  subst hiEq; exact upPath_115_eq
            · by_cases hm : i < 118
              · by_cases hm : i < 117
                · have hiEq : i = 116 := by omega
                  subst hiEq; exact upPath_116_eq
                · have hiEq : i = 117 := by omega
                  subst hiEq; exact upPath_117_eq
              · by_cases hm : i < 119
                · have hiEq : i = 118 := by omega
                  subst hiEq; exact upPath_118_eq
                · have hiEq : i = 119 := by omega
                  subst hiEq; exact upPath_119_eq
          · by_cases hm : i < 124
            · by_cases hm : i < 122
              · by_cases hm : i < 121
                · have hiEq : i = 120 := by omega
                  subst hiEq; exact upPath_120_eq
                · have hiEq : i = 121 := by omega
                  subst hiEq; exact upPath_121_eq
              · by_cases hm : i < 123
                · have hiEq : i = 122 := by omega
                  subst hiEq; exact upPath_122_eq
                · have hiEq : i = 123 := by omega
                  subst hiEq; exact upPath_123_eq
            · by_cases hm : i < 126
              · by_cases hm : i < 125
                · have hiEq : i = 124 := by omega
                  subst hiEq; exact upPath_124_eq
                · have hiEq : i = 125 := by omega
                  subst hiEq; exact upPath_125_eq
              · by_cases hm : i < 127
                · have hiEq : i = 126 := by omega
                  subst hiEq; exact upPath_126_eq
                · have hiEq : i = 127 := by omega
                  subst hiEq; exact upPath_127_eq
  · by_cases hm : i < 192
    · by_cases hm : i < 160
      · by_cases hm : i < 144
        · by_cases hm : i < 136
          · by_cases hm : i < 132
            · by_cases hm : i < 130
              · by_cases hm : i < 129
                · have hiEq : i = 128 := by omega
                  subst hiEq; exact upPath_128_eq
                · have hiEq : i = 129 := by omega
                  subst hiEq; exact upPath_129_eq
              · by_cases hm : i < 131
                · have hiEq : i = 130 := by omega
                  subst hiEq; exact upPath_130_eq
                · have hiEq : i = 131 := by omega
                  subst hiEq; exact upPath_131_eq
            · by_cases hm : i < 134
              · by_cases hm : i < 133
                · have hiEq : i = 132 := by omega
                  subst hiEq; exact upPath_132_eq
                · have hiEq : i = 133 := by omega
                  subst hiEq; exact upPath_133_eq
              · by_cases hm : i < 135
                · have hiEq : i = 134 := by omega
                  subst hiEq; exact upPath_134_eq
                · have hiEq : i = 135 := by omega
                  subst hiEq; exact upPath_135_eq
          · by_cases hm : i < 140
            · by_cases hm : i < 138
              · by_cases hm : i < 137
                · have hiEq : i = 136 := by omega
                  subst hiEq; exact upPath_136_eq
                · have hiEq : i = 137 := by omega
                  subst hiEq; exact upPath_137_eq
              · by_cases hm : i < 139
                · have hiEq : i = 138 := by omega
                  subst hiEq; exact upPath_138_eq
                · have hiEq : i = 139 := by omega
                  subst hiEq; exact upPath_139_eq
            · by_cases hm : i < 142
              · by_cases hm : i < 141
                · have hiEq : i = 140 := by omega
                  subst hiEq; exact upPath_140_eq
                · have hiEq : i = 141 := by omega
                  subst hiEq; exact upPath_141_eq
              · by_cases hm : i < 143
                · have hiEq : i = 142 := by omega
                  subst hiEq; exact upPath_142_eq
                · have hiEq : i = 143 := by omega
                  subst hiEq; exact upPath_143_eq
        · by_cases hm : i < 152
          · by_cases hm : i < 148
            · by_cases hm : i < 146
              · by_cases hm : i < 145
                · have hiEq : i = 144 := by omega
                  subst hiEq; exact upPath_144_eq
                · have hiEq : i = 145 := by omega
                  subst hiEq; exact upPath_145_eq
              · by_cases hm : i < 147
                · have hiEq : i = 146 := by omega
                  subst hiEq; exact upPath_146_eq
                · have hiEq : i = 147 := by omega
                  subst hiEq; exact upPath_147_eq
            · by_cases hm : i < 150
              · by_cases hm : i < 149
                · have hiEq : i = 148 := by omega
                  subst hiEq; exact upPath_148_eq
                · have hiEq : i = 149 := by omega
                  subst hiEq; exact upPath_149_eq
              · by_cases hm : i < 151
                · have hiEq : i = 150 := by omega
                  subst hiEq; exact upPath_150_eq
                · have hiEq : i = 151 := by omega
                  subst hiEq; exact upPath_151_eq
          · by_cases hm : i < 156
            · by_cases hm : i < 154
              · by_cases hm : i < 153
                · have hiEq : i = 152 := by omega
                  subst hiEq; exact upPath_152_eq
                · have hiEq : i = 153 := by omega
                  subst hiEq; exact upPath_153_eq
              · by_cases hm : i < 155
                · have hiEq : i = 154 := by omega
                  subst hiEq; exact upPath_154_eq
                · have hiEq : i = 155 := by omega
                  subst hiEq; exact upPath_155_eq
            · by_cases hm : i < 158
              · by_cases hm : i < 157
                · have hiEq : i = 156 := by omega
                  subst hiEq; exact upPath_156_eq
                · have hiEq : i = 157 := by omega
                  subst hiEq; exact upPath_157_eq
              · by_cases hm : i < 159
                · have hiEq : i = 158 := by omega
                  subst hiEq; exact upPath_158_eq
                · have hiEq : i = 159 := by omega
                  subst hiEq; exact upPath_159_eq
      · by_cases hm : i < 176
        · by_cases hm : i < 168
          · by_cases hm : i < 164
            · by_cases hm : i < 162
              · by_cases hm : i < 161
                · have hiEq : i = 160 := by omega
                  subst hiEq; exact upPath_160_eq
                · have hiEq : i = 161 := by omega
                  subst hiEq; exact upPath_161_eq
              · by_cases hm : i < 163
                · have hiEq : i = 162 := by omega
                  subst hiEq; exact upPath_162_eq
                · have hiEq : i = 163 := by omega
                  subst hiEq; exact upPath_163_eq
            · by_cases hm : i < 166
              · by_cases hm : i < 165
                · have hiEq : i = 164 := by omega
                  subst hiEq; exact upPath_164_eq
                · have hiEq : i = 165 := by omega
                  subst hiEq; exact upPath_165_eq
              · by_cases hm : i < 167
                · have hiEq : i = 166 := by omega
                  subst hiEq; exact upPath_166_eq
                · have hiEq : i = 167 := by omega
                  subst hiEq; exact upPath_167_eq
          · by_cases hm : i < 172
            · by_cases hm : i < 170
              · by_cases hm : i < 169
                · have hiEq : i = 168 := by omega
                  subst hiEq; exact upPath_168_eq
                · have hiEq : i = 169 := by omega
                  subst hiEq; exact upPath_169_eq
              · by_cases hm : i < 171
                · have hiEq : i = 170 := by omega
                  subst hiEq; exact upPath_170_eq
                · have hiEq : i = 171 := by omega
                  subst hiEq; exact upPath_171_eq
            · by_cases hm : i < 174
              · by_cases hm : i < 173
                · have hiEq : i = 172 := by omega
                  subst hiEq; exact upPath_172_eq
                · have hiEq : i = 173 := by omega
                  subst hiEq; exact upPath_173_eq
              · by_cases hm : i < 175
                · have hiEq : i = 174 := by omega
                  subst hiEq; exact upPath_174_eq
                · have hiEq : i = 175 := by omega
                  subst hiEq; exact upPath_175_eq
        · by_cases hm : i < 184
          · by_cases hm : i < 180
            · by_cases hm : i < 178
              · by_cases hm : i < 177
                · have hiEq : i = 176 := by omega
                  subst hiEq; exact upPath_176_eq
                · have hiEq : i = 177 := by omega
                  subst hiEq; exact upPath_177_eq
              · by_cases hm : i < 179
                · have hiEq : i = 178 := by omega
                  subst hiEq; exact upPath_178_eq
                · have hiEq : i = 179 := by omega
                  subst hiEq; exact upPath_179_eq
            · by_cases hm : i < 182
              · by_cases hm : i < 181
                · have hiEq : i = 180 := by omega
                  subst hiEq; exact upPath_180_eq
                · have hiEq : i = 181 := by omega
                  subst hiEq; exact upPath_181_eq
              · by_cases hm : i < 183
                · have hiEq : i = 182 := by omega
                  subst hiEq; exact upPath_182_eq
                · have hiEq : i = 183 := by omega
                  subst hiEq; exact upPath_183_eq
          · by_cases hm : i < 188
            · by_cases hm : i < 186
              · by_cases hm : i < 185
                · have hiEq : i = 184 := by omega
                  subst hiEq; exact upPath_184_eq
                · have hiEq : i = 185 := by omega
                  subst hiEq; exact upPath_185_eq
              · by_cases hm : i < 187
                · have hiEq : i = 186 := by omega
                  subst hiEq; exact upPath_186_eq
                · have hiEq : i = 187 := by omega
                  subst hiEq; exact upPath_187_eq
            · by_cases hm : i < 190
              · by_cases hm : i < 189
                · have hiEq : i = 188 := by omega
                  subst hiEq; exact upPath_188_eq
                · have hiEq : i = 189 := by omega
                  subst hiEq; exact upPath_189_eq
              · by_cases hm : i < 191
                · have hiEq : i = 190 := by omega
                  subst hiEq; exact upPath_190_eq
                · have hiEq : i = 191 := by omega
                  subst hiEq; exact upPath_191_eq
    · by_cases hm : i < 224
      · by_cases hm : i < 208
        · by_cases hm : i < 200
          · by_cases hm : i < 196
            · by_cases hm : i < 194
              · by_cases hm : i < 193
                · have hiEq : i = 192 := by omega
                  subst hiEq; exact upPath_192_eq
                · have hiEq : i = 193 := by omega
                  subst hiEq; exact upPath_193_eq
              · by_cases hm : i < 195
                · have hiEq : i = 194 := by omega
                  subst hiEq; exact upPath_194_eq
                · have hiEq : i = 195 := by omega
                  subst hiEq; exact upPath_195_eq
            · by_cases hm : i < 198
              · by_cases hm : i < 197
                · have hiEq : i = 196 := by omega
                  subst hiEq; exact upPath_196_eq
                · have hiEq : i = 197 := by omega
                  subst hiEq; exact upPath_197_eq
              · by_cases hm : i < 199
                · have hiEq : i = 198 := by omega
                  subst hiEq; exact upPath_198_eq
                · have hiEq : i = 199 := by omega
                  subst hiEq; exact upPath_199_eq
          · by_cases hm : i < 204
            · by_cases hm : i < 202
              · by_cases hm : i < 201
                · have hiEq : i = 200 := by omega
                  subst hiEq; exact upPath_200_eq
                · have hiEq : i = 201 := by omega
                  subst hiEq; exact upPath_201_eq
              · by_cases hm : i < 203
                · have hiEq : i = 202 := by omega
                  subst hiEq; exact upPath_202_eq
                · have hiEq : i = 203 := by omega
                  subst hiEq; exact upPath_203_eq
            · by_cases hm : i < 206
              · by_cases hm : i < 205
                · have hiEq : i = 204 := by omega
                  subst hiEq; exact upPath_204_eq
                · have hiEq : i = 205 := by omega
                  subst hiEq; exact upPath_205_eq
              · by_cases hm : i < 207
                · have hiEq : i = 206 := by omega
                  subst hiEq; exact upPath_206_eq
                · have hiEq : i = 207 := by omega
                  subst hiEq; exact upPath_207_eq
        · by_cases hm : i < 216
          · by_cases hm : i < 212
            · by_cases hm : i < 210
              · by_cases hm : i < 209
                · have hiEq : i = 208 := by omega
                  subst hiEq; exact upPath_208_eq
                · have hiEq : i = 209 := by omega
                  subst hiEq; exact upPath_209_eq
              · by_cases hm : i < 211
                · have hiEq : i = 210 := by omega
                  subst hiEq; exact upPath_210_eq
                · have hiEq : i = 211 := by omega
                  subst hiEq; exact upPath_211_eq
            · by_cases hm : i < 214
              · by_cases hm : i < 213
                · have hiEq : i = 212 := by omega
                  subst hiEq; exact upPath_212_eq
                · have hiEq : i = 213 := by omega
                  subst hiEq; exact upPath_213_eq
              · by_cases hm : i < 215
                · have hiEq : i = 214 := by omega
                  subst hiEq; exact upPath_214_eq
                · have hiEq : i = 215 := by omega
                  subst hiEq; exact upPath_215_eq
          · by_cases hm : i < 220
            · by_cases hm : i < 218
              · by_cases hm : i < 217
                · have hiEq : i = 216 := by omega
                  subst hiEq; exact upPath_216_eq
                · have hiEq : i = 217 := by omega
                  subst hiEq; exact upPath_217_eq
              · by_cases hm : i < 219
                · have hiEq : i = 218 := by omega
                  subst hiEq; exact upPath_218_eq
                · have hiEq : i = 219 := by omega
                  subst hiEq; exact upPath_219_eq
            · by_cases hm : i < 222
              · by_cases hm : i < 221
                · have hiEq : i = 220 := by omega
                  subst hiEq; exact upPath_220_eq
                · have hiEq : i = 221 := by omega
                  subst hiEq; exact upPath_221_eq
              · by_cases hm : i < 223
                · have hiEq : i = 222 := by omega
                  subst hiEq; exact upPath_222_eq
                · have hiEq : i = 223 := by omega
                  subst hiEq; exact upPath_223_eq
      · by_cases hm : i < 240
        · by_cases hm : i < 232
          · by_cases hm : i < 228
            · by_cases hm : i < 226
              · by_cases hm : i < 225
                · have hiEq : i = 224 := by omega
                  subst hiEq; exact upPath_224_eq
                · have hiEq : i = 225 := by omega
                  subst hiEq; exact upPath_225_eq
              · by_cases hm : i < 227
                · have hiEq : i = 226 := by omega
                  subst hiEq; exact upPath_226_eq
                · have hiEq : i = 227 := by omega
                  subst hiEq; exact upPath_227_eq
            · by_cases hm : i < 230
              · by_cases hm : i < 229
                · have hiEq : i = 228 := by omega
                  subst hiEq; exact upPath_228_eq
                · have hiEq : i = 229 := by omega
                  subst hiEq; exact upPath_229_eq
              · by_cases hm : i < 231
                · have hiEq : i = 230 := by omega
                  subst hiEq; exact upPath_230_eq
                · have hiEq : i = 231 := by omega
                  subst hiEq; exact upPath_231_eq
          · by_cases hm : i < 236
            · by_cases hm : i < 234
              · by_cases hm : i < 233
                · have hiEq : i = 232 := by omega
                  subst hiEq; exact upPath_232_eq
                · have hiEq : i = 233 := by omega
                  subst hiEq; exact upPath_233_eq
              · by_cases hm : i < 235
                · have hiEq : i = 234 := by omega
                  subst hiEq; exact upPath_234_eq
                · have hiEq : i = 235 := by omega
                  subst hiEq; exact upPath_235_eq
            · by_cases hm : i < 238
              · by_cases hm : i < 237
                · have hiEq : i = 236 := by omega
                  subst hiEq; exact upPath_236_eq
                · have hiEq : i = 237 := by omega
                  subst hiEq; exact upPath_237_eq
              · by_cases hm : i < 239
                · have hiEq : i = 238 := by omega
                  subst hiEq; exact upPath_238_eq
                · have hiEq : i = 239 := by omega
                  subst hiEq; exact upPath_239_eq
        · by_cases hm : i < 248
          · by_cases hm : i < 244
            · by_cases hm : i < 242
              · by_cases hm : i < 241
                · have hiEq : i = 240 := by omega
                  subst hiEq; exact upPath_240_eq
                · have hiEq : i = 241 := by omega
                  subst hiEq; exact upPath_241_eq
              · by_cases hm : i < 243
                · have hiEq : i = 242 := by omega
                  subst hiEq; exact upPath_242_eq
                · have hiEq : i = 243 := by omega
                  subst hiEq; exact upPath_243_eq
            · by_cases hm : i < 246
              · by_cases hm : i < 245
                · have hiEq : i = 244 := by omega
                  subst hiEq; exact upPath_244_eq
                · have hiEq : i = 245 := by omega
                  subst hiEq; exact upPath_245_eq
              · by_cases hm : i < 247
                · have hiEq : i = 246 := by omega
                  subst hiEq; exact upPath_246_eq
                · have hiEq : i = 247 := by omega
                  subst hiEq; exact upPath_247_eq
          · by_cases hm : i < 252
            · by_cases hm : i < 250
              · by_cases hm : i < 249
                · have hiEq : i = 248 := by omega
                  subst hiEq; exact upPath_248_eq
                · have hiEq : i = 249 := by omega
                  subst hiEq; exact upPath_249_eq
              · by_cases hm : i < 251
                · have hiEq : i = 250 := by omega
                  subst hiEq; exact upPath_250_eq
                · have hiEq : i = 251 := by omega
                  subst hiEq; exact upPath_251_eq
            · by_cases hm : i < 254
              · by_cases hm : i < 253
                · have hiEq : i = 252 := by omega
                  subst hiEq; exact upPath_252_eq
                · have hiEq : i = 253 := by omega
                  subst hiEq; exact upPath_253_eq
              · by_cases hm : i < 255
                · have hiEq : i = 254 := by omega
                  subst hiEq; exact upPath_254_eq
                · have hiEq : i = 255 := by omega
                  subst hiEq; exact upPath_255_eq

theorem upPanel_ok (i : ℕ) (hi : i < N_UP_PANELS) :
    let st := upPanelState i
    verifyUpperPanelTreeFast getTree getKS getHeight st.2.2.2.2 N_SEGS 28 st.1 st.2.1 st.2.2.1 st.2.2.2.1 (upPanelCmds i) = (true, []) := by
  have hN : N_UP_PANELS = 256 := rfl
  by_cases hm : i < 128
  · by_cases hm : i < 64
    · by_cases hm : i < 32
      · by_cases hm : i < 16
        · by_cases hm : i < 8
          · by_cases hm : i < 4
            · by_cases hm : i < 2
              · by_cases hm : i < 1
                · have hiEq : i = 0 := by omega
                  subst hiEq; exact upPanel_000_ok
                · have hiEq : i = 1 := by omega
                  subst hiEq; exact upPanel_001_ok
              · by_cases hm : i < 3
                · have hiEq : i = 2 := by omega
                  subst hiEq; exact upPanel_002_ok
                · have hiEq : i = 3 := by omega
                  subst hiEq; exact upPanel_003_ok
            · by_cases hm : i < 6
              · by_cases hm : i < 5
                · have hiEq : i = 4 := by omega
                  subst hiEq; exact upPanel_004_ok
                · have hiEq : i = 5 := by omega
                  subst hiEq; exact upPanel_005_ok
              · by_cases hm : i < 7
                · have hiEq : i = 6 := by omega
                  subst hiEq; exact upPanel_006_ok
                · have hiEq : i = 7 := by omega
                  subst hiEq; exact upPanel_007_ok
          · by_cases hm : i < 12
            · by_cases hm : i < 10
              · by_cases hm : i < 9
                · have hiEq : i = 8 := by omega
                  subst hiEq; exact upPanel_008_ok
                · have hiEq : i = 9 := by omega
                  subst hiEq; exact upPanel_009_ok
              · by_cases hm : i < 11
                · have hiEq : i = 10 := by omega
                  subst hiEq; exact upPanel_010_ok
                · have hiEq : i = 11 := by omega
                  subst hiEq; exact upPanel_011_ok
            · by_cases hm : i < 14
              · by_cases hm : i < 13
                · have hiEq : i = 12 := by omega
                  subst hiEq; exact upPanel_012_ok
                · have hiEq : i = 13 := by omega
                  subst hiEq; exact upPanel_013_ok
              · by_cases hm : i < 15
                · have hiEq : i = 14 := by omega
                  subst hiEq; exact upPanel_014_ok
                · have hiEq : i = 15 := by omega
                  subst hiEq; exact upPanel_015_ok
        · by_cases hm : i < 24
          · by_cases hm : i < 20
            · by_cases hm : i < 18
              · by_cases hm : i < 17
                · have hiEq : i = 16 := by omega
                  subst hiEq; exact upPanel_016_ok
                · have hiEq : i = 17 := by omega
                  subst hiEq; exact upPanel_017_ok
              · by_cases hm : i < 19
                · have hiEq : i = 18 := by omega
                  subst hiEq; exact upPanel_018_ok
                · have hiEq : i = 19 := by omega
                  subst hiEq; exact upPanel_019_ok
            · by_cases hm : i < 22
              · by_cases hm : i < 21
                · have hiEq : i = 20 := by omega
                  subst hiEq; exact upPanel_020_ok
                · have hiEq : i = 21 := by omega
                  subst hiEq; exact upPanel_021_ok
              · by_cases hm : i < 23
                · have hiEq : i = 22 := by omega
                  subst hiEq; exact upPanel_022_ok
                · have hiEq : i = 23 := by omega
                  subst hiEq; exact upPanel_023_ok
          · by_cases hm : i < 28
            · by_cases hm : i < 26
              · by_cases hm : i < 25
                · have hiEq : i = 24 := by omega
                  subst hiEq; exact upPanel_024_ok
                · have hiEq : i = 25 := by omega
                  subst hiEq; exact upPanel_025_ok
              · by_cases hm : i < 27
                · have hiEq : i = 26 := by omega
                  subst hiEq; exact upPanel_026_ok
                · have hiEq : i = 27 := by omega
                  subst hiEq; exact upPanel_027_ok
            · by_cases hm : i < 30
              · by_cases hm : i < 29
                · have hiEq : i = 28 := by omega
                  subst hiEq; exact upPanel_028_ok
                · have hiEq : i = 29 := by omega
                  subst hiEq; exact upPanel_029_ok
              · by_cases hm : i < 31
                · have hiEq : i = 30 := by omega
                  subst hiEq; exact upPanel_030_ok
                · have hiEq : i = 31 := by omega
                  subst hiEq; exact upPanel_031_ok
      · by_cases hm : i < 48
        · by_cases hm : i < 40
          · by_cases hm : i < 36
            · by_cases hm : i < 34
              · by_cases hm : i < 33
                · have hiEq : i = 32 := by omega
                  subst hiEq; exact upPanel_032_ok
                · have hiEq : i = 33 := by omega
                  subst hiEq; exact upPanel_033_ok
              · by_cases hm : i < 35
                · have hiEq : i = 34 := by omega
                  subst hiEq; exact upPanel_034_ok
                · have hiEq : i = 35 := by omega
                  subst hiEq; exact upPanel_035_ok
            · by_cases hm : i < 38
              · by_cases hm : i < 37
                · have hiEq : i = 36 := by omega
                  subst hiEq; exact upPanel_036_ok
                · have hiEq : i = 37 := by omega
                  subst hiEq; exact upPanel_037_ok
              · by_cases hm : i < 39
                · have hiEq : i = 38 := by omega
                  subst hiEq; exact upPanel_038_ok
                · have hiEq : i = 39 := by omega
                  subst hiEq; exact upPanel_039_ok
          · by_cases hm : i < 44
            · by_cases hm : i < 42
              · by_cases hm : i < 41
                · have hiEq : i = 40 := by omega
                  subst hiEq; exact upPanel_040_ok
                · have hiEq : i = 41 := by omega
                  subst hiEq; exact upPanel_041_ok
              · by_cases hm : i < 43
                · have hiEq : i = 42 := by omega
                  subst hiEq; exact upPanel_042_ok
                · have hiEq : i = 43 := by omega
                  subst hiEq; exact upPanel_043_ok
            · by_cases hm : i < 46
              · by_cases hm : i < 45
                · have hiEq : i = 44 := by omega
                  subst hiEq; exact upPanel_044_ok
                · have hiEq : i = 45 := by omega
                  subst hiEq; exact upPanel_045_ok
              · by_cases hm : i < 47
                · have hiEq : i = 46 := by omega
                  subst hiEq; exact upPanel_046_ok
                · have hiEq : i = 47 := by omega
                  subst hiEq; exact upPanel_047_ok
        · by_cases hm : i < 56
          · by_cases hm : i < 52
            · by_cases hm : i < 50
              · by_cases hm : i < 49
                · have hiEq : i = 48 := by omega
                  subst hiEq; exact upPanel_048_ok
                · have hiEq : i = 49 := by omega
                  subst hiEq; exact upPanel_049_ok
              · by_cases hm : i < 51
                · have hiEq : i = 50 := by omega
                  subst hiEq; exact upPanel_050_ok
                · have hiEq : i = 51 := by omega
                  subst hiEq; exact upPanel_051_ok
            · by_cases hm : i < 54
              · by_cases hm : i < 53
                · have hiEq : i = 52 := by omega
                  subst hiEq; exact upPanel_052_ok
                · have hiEq : i = 53 := by omega
                  subst hiEq; exact upPanel_053_ok
              · by_cases hm : i < 55
                · have hiEq : i = 54 := by omega
                  subst hiEq; exact upPanel_054_ok
                · have hiEq : i = 55 := by omega
                  subst hiEq; exact upPanel_055_ok
          · by_cases hm : i < 60
            · by_cases hm : i < 58
              · by_cases hm : i < 57
                · have hiEq : i = 56 := by omega
                  subst hiEq; exact upPanel_056_ok
                · have hiEq : i = 57 := by omega
                  subst hiEq; exact upPanel_057_ok
              · by_cases hm : i < 59
                · have hiEq : i = 58 := by omega
                  subst hiEq; exact upPanel_058_ok
                · have hiEq : i = 59 := by omega
                  subst hiEq; exact upPanel_059_ok
            · by_cases hm : i < 62
              · by_cases hm : i < 61
                · have hiEq : i = 60 := by omega
                  subst hiEq; exact upPanel_060_ok
                · have hiEq : i = 61 := by omega
                  subst hiEq; exact upPanel_061_ok
              · by_cases hm : i < 63
                · have hiEq : i = 62 := by omega
                  subst hiEq; exact upPanel_062_ok
                · have hiEq : i = 63 := by omega
                  subst hiEq; exact upPanel_063_ok
    · by_cases hm : i < 96
      · by_cases hm : i < 80
        · by_cases hm : i < 72
          · by_cases hm : i < 68
            · by_cases hm : i < 66
              · by_cases hm : i < 65
                · have hiEq : i = 64 := by omega
                  subst hiEq; exact upPanel_064_ok
                · have hiEq : i = 65 := by omega
                  subst hiEq; exact upPanel_065_ok
              · by_cases hm : i < 67
                · have hiEq : i = 66 := by omega
                  subst hiEq; exact upPanel_066_ok
                · have hiEq : i = 67 := by omega
                  subst hiEq; exact upPanel_067_ok
            · by_cases hm : i < 70
              · by_cases hm : i < 69
                · have hiEq : i = 68 := by omega
                  subst hiEq; exact upPanel_068_ok
                · have hiEq : i = 69 := by omega
                  subst hiEq; exact upPanel_069_ok
              · by_cases hm : i < 71
                · have hiEq : i = 70 := by omega
                  subst hiEq; exact upPanel_070_ok
                · have hiEq : i = 71 := by omega
                  subst hiEq; exact upPanel_071_ok
          · by_cases hm : i < 76
            · by_cases hm : i < 74
              · by_cases hm : i < 73
                · have hiEq : i = 72 := by omega
                  subst hiEq; exact upPanel_072_ok
                · have hiEq : i = 73 := by omega
                  subst hiEq; exact upPanel_073_ok
              · by_cases hm : i < 75
                · have hiEq : i = 74 := by omega
                  subst hiEq; exact upPanel_074_ok
                · have hiEq : i = 75 := by omega
                  subst hiEq; exact upPanel_075_ok
            · by_cases hm : i < 78
              · by_cases hm : i < 77
                · have hiEq : i = 76 := by omega
                  subst hiEq; exact upPanel_076_ok
                · have hiEq : i = 77 := by omega
                  subst hiEq; exact upPanel_077_ok
              · by_cases hm : i < 79
                · have hiEq : i = 78 := by omega
                  subst hiEq; exact upPanel_078_ok
                · have hiEq : i = 79 := by omega
                  subst hiEq; exact upPanel_079_ok
        · by_cases hm : i < 88
          · by_cases hm : i < 84
            · by_cases hm : i < 82
              · by_cases hm : i < 81
                · have hiEq : i = 80 := by omega
                  subst hiEq; exact upPanel_080_ok
                · have hiEq : i = 81 := by omega
                  subst hiEq; exact upPanel_081_ok
              · by_cases hm : i < 83
                · have hiEq : i = 82 := by omega
                  subst hiEq; exact upPanel_082_ok
                · have hiEq : i = 83 := by omega
                  subst hiEq; exact upPanel_083_ok
            · by_cases hm : i < 86
              · by_cases hm : i < 85
                · have hiEq : i = 84 := by omega
                  subst hiEq; exact upPanel_084_ok
                · have hiEq : i = 85 := by omega
                  subst hiEq; exact upPanel_085_ok
              · by_cases hm : i < 87
                · have hiEq : i = 86 := by omega
                  subst hiEq; exact upPanel_086_ok
                · have hiEq : i = 87 := by omega
                  subst hiEq; exact upPanel_087_ok
          · by_cases hm : i < 92
            · by_cases hm : i < 90
              · by_cases hm : i < 89
                · have hiEq : i = 88 := by omega
                  subst hiEq; exact upPanel_088_ok
                · have hiEq : i = 89 := by omega
                  subst hiEq; exact upPanel_089_ok
              · by_cases hm : i < 91
                · have hiEq : i = 90 := by omega
                  subst hiEq; exact upPanel_090_ok
                · have hiEq : i = 91 := by omega
                  subst hiEq; exact upPanel_091_ok
            · by_cases hm : i < 94
              · by_cases hm : i < 93
                · have hiEq : i = 92 := by omega
                  subst hiEq; exact upPanel_092_ok
                · have hiEq : i = 93 := by omega
                  subst hiEq; exact upPanel_093_ok
              · by_cases hm : i < 95
                · have hiEq : i = 94 := by omega
                  subst hiEq; exact upPanel_094_ok
                · have hiEq : i = 95 := by omega
                  subst hiEq; exact upPanel_095_ok
      · by_cases hm : i < 112
        · by_cases hm : i < 104
          · by_cases hm : i < 100
            · by_cases hm : i < 98
              · by_cases hm : i < 97
                · have hiEq : i = 96 := by omega
                  subst hiEq; exact upPanel_096_ok
                · have hiEq : i = 97 := by omega
                  subst hiEq; exact upPanel_097_ok
              · by_cases hm : i < 99
                · have hiEq : i = 98 := by omega
                  subst hiEq; exact upPanel_098_ok
                · have hiEq : i = 99 := by omega
                  subst hiEq; exact upPanel_099_ok
            · by_cases hm : i < 102
              · by_cases hm : i < 101
                · have hiEq : i = 100 := by omega
                  subst hiEq; exact upPanel_100_ok
                · have hiEq : i = 101 := by omega
                  subst hiEq; exact upPanel_101_ok
              · by_cases hm : i < 103
                · have hiEq : i = 102 := by omega
                  subst hiEq; exact upPanel_102_ok
                · have hiEq : i = 103 := by omega
                  subst hiEq; exact upPanel_103_ok
          · by_cases hm : i < 108
            · by_cases hm : i < 106
              · by_cases hm : i < 105
                · have hiEq : i = 104 := by omega
                  subst hiEq; exact upPanel_104_ok
                · have hiEq : i = 105 := by omega
                  subst hiEq; exact upPanel_105_ok
              · by_cases hm : i < 107
                · have hiEq : i = 106 := by omega
                  subst hiEq; exact upPanel_106_ok
                · have hiEq : i = 107 := by omega
                  subst hiEq; exact upPanel_107_ok
            · by_cases hm : i < 110
              · by_cases hm : i < 109
                · have hiEq : i = 108 := by omega
                  subst hiEq; exact upPanel_108_ok
                · have hiEq : i = 109 := by omega
                  subst hiEq; exact upPanel_109_ok
              · by_cases hm : i < 111
                · have hiEq : i = 110 := by omega
                  subst hiEq; exact upPanel_110_ok
                · have hiEq : i = 111 := by omega
                  subst hiEq; exact upPanel_111_ok
        · by_cases hm : i < 120
          · by_cases hm : i < 116
            · by_cases hm : i < 114
              · by_cases hm : i < 113
                · have hiEq : i = 112 := by omega
                  subst hiEq; exact upPanel_112_ok
                · have hiEq : i = 113 := by omega
                  subst hiEq; exact upPanel_113_ok
              · by_cases hm : i < 115
                · have hiEq : i = 114 := by omega
                  subst hiEq; exact upPanel_114_ok
                · have hiEq : i = 115 := by omega
                  subst hiEq; exact upPanel_115_ok
            · by_cases hm : i < 118
              · by_cases hm : i < 117
                · have hiEq : i = 116 := by omega
                  subst hiEq; exact upPanel_116_ok
                · have hiEq : i = 117 := by omega
                  subst hiEq; exact upPanel_117_ok
              · by_cases hm : i < 119
                · have hiEq : i = 118 := by omega
                  subst hiEq; exact upPanel_118_ok
                · have hiEq : i = 119 := by omega
                  subst hiEq; exact upPanel_119_ok
          · by_cases hm : i < 124
            · by_cases hm : i < 122
              · by_cases hm : i < 121
                · have hiEq : i = 120 := by omega
                  subst hiEq; exact upPanel_120_ok
                · have hiEq : i = 121 := by omega
                  subst hiEq; exact upPanel_121_ok
              · by_cases hm : i < 123
                · have hiEq : i = 122 := by omega
                  subst hiEq; exact upPanel_122_ok
                · have hiEq : i = 123 := by omega
                  subst hiEq; exact upPanel_123_ok
            · by_cases hm : i < 126
              · by_cases hm : i < 125
                · have hiEq : i = 124 := by omega
                  subst hiEq; exact upPanel_124_ok
                · have hiEq : i = 125 := by omega
                  subst hiEq; exact upPanel_125_ok
              · by_cases hm : i < 127
                · have hiEq : i = 126 := by omega
                  subst hiEq; exact upPanel_126_ok
                · have hiEq : i = 127 := by omega
                  subst hiEq; exact upPanel_127_ok
  · by_cases hm : i < 192
    · by_cases hm : i < 160
      · by_cases hm : i < 144
        · by_cases hm : i < 136
          · by_cases hm : i < 132
            · by_cases hm : i < 130
              · by_cases hm : i < 129
                · have hiEq : i = 128 := by omega
                  subst hiEq; exact upPanel_128_ok
                · have hiEq : i = 129 := by omega
                  subst hiEq; exact upPanel_129_ok
              · by_cases hm : i < 131
                · have hiEq : i = 130 := by omega
                  subst hiEq; exact upPanel_130_ok
                · have hiEq : i = 131 := by omega
                  subst hiEq; exact upPanel_131_ok
            · by_cases hm : i < 134
              · by_cases hm : i < 133
                · have hiEq : i = 132 := by omega
                  subst hiEq; exact upPanel_132_ok
                · have hiEq : i = 133 := by omega
                  subst hiEq; exact upPanel_133_ok
              · by_cases hm : i < 135
                · have hiEq : i = 134 := by omega
                  subst hiEq; exact upPanel_134_ok
                · have hiEq : i = 135 := by omega
                  subst hiEq; exact upPanel_135_ok
          · by_cases hm : i < 140
            · by_cases hm : i < 138
              · by_cases hm : i < 137
                · have hiEq : i = 136 := by omega
                  subst hiEq; exact upPanel_136_ok
                · have hiEq : i = 137 := by omega
                  subst hiEq; exact upPanel_137_ok
              · by_cases hm : i < 139
                · have hiEq : i = 138 := by omega
                  subst hiEq; exact upPanel_138_ok
                · have hiEq : i = 139 := by omega
                  subst hiEq; exact upPanel_139_ok
            · by_cases hm : i < 142
              · by_cases hm : i < 141
                · have hiEq : i = 140 := by omega
                  subst hiEq; exact upPanel_140_ok
                · have hiEq : i = 141 := by omega
                  subst hiEq; exact upPanel_141_ok
              · by_cases hm : i < 143
                · have hiEq : i = 142 := by omega
                  subst hiEq; exact upPanel_142_ok
                · have hiEq : i = 143 := by omega
                  subst hiEq; exact upPanel_143_ok
        · by_cases hm : i < 152
          · by_cases hm : i < 148
            · by_cases hm : i < 146
              · by_cases hm : i < 145
                · have hiEq : i = 144 := by omega
                  subst hiEq; exact upPanel_144_ok
                · have hiEq : i = 145 := by omega
                  subst hiEq; exact upPanel_145_ok
              · by_cases hm : i < 147
                · have hiEq : i = 146 := by omega
                  subst hiEq; exact upPanel_146_ok
                · have hiEq : i = 147 := by omega
                  subst hiEq; exact upPanel_147_ok
            · by_cases hm : i < 150
              · by_cases hm : i < 149
                · have hiEq : i = 148 := by omega
                  subst hiEq; exact upPanel_148_ok
                · have hiEq : i = 149 := by omega
                  subst hiEq; exact upPanel_149_ok
              · by_cases hm : i < 151
                · have hiEq : i = 150 := by omega
                  subst hiEq; exact upPanel_150_ok
                · have hiEq : i = 151 := by omega
                  subst hiEq; exact upPanel_151_ok
          · by_cases hm : i < 156
            · by_cases hm : i < 154
              · by_cases hm : i < 153
                · have hiEq : i = 152 := by omega
                  subst hiEq; exact upPanel_152_ok
                · have hiEq : i = 153 := by omega
                  subst hiEq; exact upPanel_153_ok
              · by_cases hm : i < 155
                · have hiEq : i = 154 := by omega
                  subst hiEq; exact upPanel_154_ok
                · have hiEq : i = 155 := by omega
                  subst hiEq; exact upPanel_155_ok
            · by_cases hm : i < 158
              · by_cases hm : i < 157
                · have hiEq : i = 156 := by omega
                  subst hiEq; exact upPanel_156_ok
                · have hiEq : i = 157 := by omega
                  subst hiEq; exact upPanel_157_ok
              · by_cases hm : i < 159
                · have hiEq : i = 158 := by omega
                  subst hiEq; exact upPanel_158_ok
                · have hiEq : i = 159 := by omega
                  subst hiEq; exact upPanel_159_ok
      · by_cases hm : i < 176
        · by_cases hm : i < 168
          · by_cases hm : i < 164
            · by_cases hm : i < 162
              · by_cases hm : i < 161
                · have hiEq : i = 160 := by omega
                  subst hiEq; exact upPanel_160_ok
                · have hiEq : i = 161 := by omega
                  subst hiEq; exact upPanel_161_ok
              · by_cases hm : i < 163
                · have hiEq : i = 162 := by omega
                  subst hiEq; exact upPanel_162_ok
                · have hiEq : i = 163 := by omega
                  subst hiEq; exact upPanel_163_ok
            · by_cases hm : i < 166
              · by_cases hm : i < 165
                · have hiEq : i = 164 := by omega
                  subst hiEq; exact upPanel_164_ok
                · have hiEq : i = 165 := by omega
                  subst hiEq; exact upPanel_165_ok
              · by_cases hm : i < 167
                · have hiEq : i = 166 := by omega
                  subst hiEq; exact upPanel_166_ok
                · have hiEq : i = 167 := by omega
                  subst hiEq; exact upPanel_167_ok
          · by_cases hm : i < 172
            · by_cases hm : i < 170
              · by_cases hm : i < 169
                · have hiEq : i = 168 := by omega
                  subst hiEq; exact upPanel_168_ok
                · have hiEq : i = 169 := by omega
                  subst hiEq; exact upPanel_169_ok
              · by_cases hm : i < 171
                · have hiEq : i = 170 := by omega
                  subst hiEq; exact upPanel_170_ok
                · have hiEq : i = 171 := by omega
                  subst hiEq; exact upPanel_171_ok
            · by_cases hm : i < 174
              · by_cases hm : i < 173
                · have hiEq : i = 172 := by omega
                  subst hiEq; exact upPanel_172_ok
                · have hiEq : i = 173 := by omega
                  subst hiEq; exact upPanel_173_ok
              · by_cases hm : i < 175
                · have hiEq : i = 174 := by omega
                  subst hiEq; exact upPanel_174_ok
                · have hiEq : i = 175 := by omega
                  subst hiEq; exact upPanel_175_ok
        · by_cases hm : i < 184
          · by_cases hm : i < 180
            · by_cases hm : i < 178
              · by_cases hm : i < 177
                · have hiEq : i = 176 := by omega
                  subst hiEq; exact upPanel_176_ok
                · have hiEq : i = 177 := by omega
                  subst hiEq; exact upPanel_177_ok
              · by_cases hm : i < 179
                · have hiEq : i = 178 := by omega
                  subst hiEq; exact upPanel_178_ok
                · have hiEq : i = 179 := by omega
                  subst hiEq; exact upPanel_179_ok
            · by_cases hm : i < 182
              · by_cases hm : i < 181
                · have hiEq : i = 180 := by omega
                  subst hiEq; exact upPanel_180_ok
                · have hiEq : i = 181 := by omega
                  subst hiEq; exact upPanel_181_ok
              · by_cases hm : i < 183
                · have hiEq : i = 182 := by omega
                  subst hiEq; exact upPanel_182_ok
                · have hiEq : i = 183 := by omega
                  subst hiEq; exact upPanel_183_ok
          · by_cases hm : i < 188
            · by_cases hm : i < 186
              · by_cases hm : i < 185
                · have hiEq : i = 184 := by omega
                  subst hiEq; exact upPanel_184_ok
                · have hiEq : i = 185 := by omega
                  subst hiEq; exact upPanel_185_ok
              · by_cases hm : i < 187
                · have hiEq : i = 186 := by omega
                  subst hiEq; exact upPanel_186_ok
                · have hiEq : i = 187 := by omega
                  subst hiEq; exact upPanel_187_ok
            · by_cases hm : i < 190
              · by_cases hm : i < 189
                · have hiEq : i = 188 := by omega
                  subst hiEq; exact upPanel_188_ok
                · have hiEq : i = 189 := by omega
                  subst hiEq; exact upPanel_189_ok
              · by_cases hm : i < 191
                · have hiEq : i = 190 := by omega
                  subst hiEq; exact upPanel_190_ok
                · have hiEq : i = 191 := by omega
                  subst hiEq; exact upPanel_191_ok
    · by_cases hm : i < 224
      · by_cases hm : i < 208
        · by_cases hm : i < 200
          · by_cases hm : i < 196
            · by_cases hm : i < 194
              · by_cases hm : i < 193
                · have hiEq : i = 192 := by omega
                  subst hiEq; exact upPanel_192_ok
                · have hiEq : i = 193 := by omega
                  subst hiEq; exact upPanel_193_ok
              · by_cases hm : i < 195
                · have hiEq : i = 194 := by omega
                  subst hiEq; exact upPanel_194_ok
                · have hiEq : i = 195 := by omega
                  subst hiEq; exact upPanel_195_ok
            · by_cases hm : i < 198
              · by_cases hm : i < 197
                · have hiEq : i = 196 := by omega
                  subst hiEq; exact upPanel_196_ok
                · have hiEq : i = 197 := by omega
                  subst hiEq; exact upPanel_197_ok
              · by_cases hm : i < 199
                · have hiEq : i = 198 := by omega
                  subst hiEq; exact upPanel_198_ok
                · have hiEq : i = 199 := by omega
                  subst hiEq; exact upPanel_199_ok
          · by_cases hm : i < 204
            · by_cases hm : i < 202
              · by_cases hm : i < 201
                · have hiEq : i = 200 := by omega
                  subst hiEq; exact upPanel_200_ok
                · have hiEq : i = 201 := by omega
                  subst hiEq; exact upPanel_201_ok
              · by_cases hm : i < 203
                · have hiEq : i = 202 := by omega
                  subst hiEq; exact upPanel_202_ok
                · have hiEq : i = 203 := by omega
                  subst hiEq; exact upPanel_203_ok
            · by_cases hm : i < 206
              · by_cases hm : i < 205
                · have hiEq : i = 204 := by omega
                  subst hiEq; exact upPanel_204_ok
                · have hiEq : i = 205 := by omega
                  subst hiEq; exact upPanel_205_ok
              · by_cases hm : i < 207
                · have hiEq : i = 206 := by omega
                  subst hiEq; exact upPanel_206_ok
                · have hiEq : i = 207 := by omega
                  subst hiEq; exact upPanel_207_ok
        · by_cases hm : i < 216
          · by_cases hm : i < 212
            · by_cases hm : i < 210
              · by_cases hm : i < 209
                · have hiEq : i = 208 := by omega
                  subst hiEq; exact upPanel_208_ok
                · have hiEq : i = 209 := by omega
                  subst hiEq; exact upPanel_209_ok
              · by_cases hm : i < 211
                · have hiEq : i = 210 := by omega
                  subst hiEq; exact upPanel_210_ok
                · have hiEq : i = 211 := by omega
                  subst hiEq; exact upPanel_211_ok
            · by_cases hm : i < 214
              · by_cases hm : i < 213
                · have hiEq : i = 212 := by omega
                  subst hiEq; exact upPanel_212_ok
                · have hiEq : i = 213 := by omega
                  subst hiEq; exact upPanel_213_ok
              · by_cases hm : i < 215
                · have hiEq : i = 214 := by omega
                  subst hiEq; exact upPanel_214_ok
                · have hiEq : i = 215 := by omega
                  subst hiEq; exact upPanel_215_ok
          · by_cases hm : i < 220
            · by_cases hm : i < 218
              · by_cases hm : i < 217
                · have hiEq : i = 216 := by omega
                  subst hiEq; exact upPanel_216_ok
                · have hiEq : i = 217 := by omega
                  subst hiEq; exact upPanel_217_ok
              · by_cases hm : i < 219
                · have hiEq : i = 218 := by omega
                  subst hiEq; exact upPanel_218_ok
                · have hiEq : i = 219 := by omega
                  subst hiEq; exact upPanel_219_ok
            · by_cases hm : i < 222
              · by_cases hm : i < 221
                · have hiEq : i = 220 := by omega
                  subst hiEq; exact upPanel_220_ok
                · have hiEq : i = 221 := by omega
                  subst hiEq; exact upPanel_221_ok
              · by_cases hm : i < 223
                · have hiEq : i = 222 := by omega
                  subst hiEq; exact upPanel_222_ok
                · have hiEq : i = 223 := by omega
                  subst hiEq; exact upPanel_223_ok
      · by_cases hm : i < 240
        · by_cases hm : i < 232
          · by_cases hm : i < 228
            · by_cases hm : i < 226
              · by_cases hm : i < 225
                · have hiEq : i = 224 := by omega
                  subst hiEq; exact upPanel_224_ok
                · have hiEq : i = 225 := by omega
                  subst hiEq; exact upPanel_225_ok
              · by_cases hm : i < 227
                · have hiEq : i = 226 := by omega
                  subst hiEq; exact upPanel_226_ok
                · have hiEq : i = 227 := by omega
                  subst hiEq; exact upPanel_227_ok
            · by_cases hm : i < 230
              · by_cases hm : i < 229
                · have hiEq : i = 228 := by omega
                  subst hiEq; exact upPanel_228_ok
                · have hiEq : i = 229 := by omega
                  subst hiEq; exact upPanel_229_ok
              · by_cases hm : i < 231
                · have hiEq : i = 230 := by omega
                  subst hiEq; exact upPanel_230_ok
                · have hiEq : i = 231 := by omega
                  subst hiEq; exact upPanel_231_ok
          · by_cases hm : i < 236
            · by_cases hm : i < 234
              · by_cases hm : i < 233
                · have hiEq : i = 232 := by omega
                  subst hiEq; exact upPanel_232_ok
                · have hiEq : i = 233 := by omega
                  subst hiEq; exact upPanel_233_ok
              · by_cases hm : i < 235
                · have hiEq : i = 234 := by omega
                  subst hiEq; exact upPanel_234_ok
                · have hiEq : i = 235 := by omega
                  subst hiEq; exact upPanel_235_ok
            · by_cases hm : i < 238
              · by_cases hm : i < 237
                · have hiEq : i = 236 := by omega
                  subst hiEq; exact upPanel_236_ok
                · have hiEq : i = 237 := by omega
                  subst hiEq; exact upPanel_237_ok
              · by_cases hm : i < 239
                · have hiEq : i = 238 := by omega
                  subst hiEq; exact upPanel_238_ok
                · have hiEq : i = 239 := by omega
                  subst hiEq; exact upPanel_239_ok
        · by_cases hm : i < 248
          · by_cases hm : i < 244
            · by_cases hm : i < 242
              · by_cases hm : i < 241
                · have hiEq : i = 240 := by omega
                  subst hiEq; exact upPanel_240_ok
                · have hiEq : i = 241 := by omega
                  subst hiEq; exact upPanel_241_ok
              · by_cases hm : i < 243
                · have hiEq : i = 242 := by omega
                  subst hiEq; exact upPanel_242_ok
                · have hiEq : i = 243 := by omega
                  subst hiEq; exact upPanel_243_ok
            · by_cases hm : i < 246
              · by_cases hm : i < 245
                · have hiEq : i = 244 := by omega
                  subst hiEq; exact upPanel_244_ok
                · have hiEq : i = 245 := by omega
                  subst hiEq; exact upPanel_245_ok
              · by_cases hm : i < 247
                · have hiEq : i = 246 := by omega
                  subst hiEq; exact upPanel_246_ok
                · have hiEq : i = 247 := by omega
                  subst hiEq; exact upPanel_247_ok
          · by_cases hm : i < 252
            · by_cases hm : i < 250
              · by_cases hm : i < 249
                · have hiEq : i = 248 := by omega
                  subst hiEq; exact upPanel_248_ok
                · have hiEq : i = 249 := by omega
                  subst hiEq; exact upPanel_249_ok
              · by_cases hm : i < 251
                · have hiEq : i = 250 := by omega
                  subst hiEq; exact upPanel_250_ok
                · have hiEq : i = 251 := by omega
                  subst hiEq; exact upPanel_251_ok
            · by_cases hm : i < 254
              · by_cases hm : i < 253
                · have hiEq : i = 252 := by omega
                  subst hiEq; exact upPanel_252_ok
                · have hiEq : i = 253 := by omega
                  subst hiEq; exact upPanel_253_ok
              · by_cases hm : i < 255
                · have hiEq : i = 254 := by omega
                  subst hiEq; exact upPanel_254_ok
                · have hiEq : i = 255 := by omega
                  subst hiEq; exact upPanel_255_ok

private theorem checkUpPanelTile_extract : ∀ (n : ℕ), checkUpPanelTile n = true →
    ∀ i < n,
      (upPanelPath i).length ≤ 30 ∧
      (if i = 255 then (upPanelState i).1 + (upPanelState i).2.1 = getKnot N_SEGS
       else (upPanelState i).1 + (upPanelState i).2.1 = (upPanelState (i + 1)).1 - (upPanelState (i + 1)).2.1) := by
  intro n; induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro hchk i hi
    unfold checkUpPanelTile at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hLen, hTile⟩, hRest⟩ := hchk
    by_cases hni : i = n
    · subst hni
      refine ⟨hLen, ?_⟩
      by_cases hlast : i = 255
      · subst hlast; simpa using hTile
      · have hne : (i == 255) = false := beq_false_of_ne hlast
        rw [ite_eq_right hlast]; rw [ite_eq_right (by simp [hne])] at hTile
        simpa using hTile
    · exact ih hRest i (by omega)

theorem root_nodesNegTwoPot_upper (x : ℝ) :
    nodesNegTwoPot eCert GCert getTree [0] x =
      (-2) * ∫ y, Real.log |x - y| * Trace86.pwLin N_SEGS eCert GCert y := by
  rw [nodesNegTwoPot_cons, nodesNegTwoPot_nil, add_zero, certTree_root_bounds.1, certTree_root_bounds.2,
      Nat.Ico_zero_eq_range]
  apply congrArg ((-2 : ℝ) * ·)
  have hfun : (fun y => Real.log |x - y| * Trace86.pwLin N_SEGS eCert GCert y) =
      fun y => ∑ k ∈ Finset.range N_SEGS, Real.log |x - y| * pwPiece eCert GCert k y := by
    funext y; rw [pwLin_eq_sum_pwPiece, Finset.mul_sum]
  rw [hfun, integral_finsetSum]
  intro k hk
  have hlog : (fun y => Real.log |x - y| * pwPiece eCert GCert k y) =
      fun y => Real.log (y - x) * pwPiece eCert GCert k y := by
    funext y; rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]
  rw [hlog, mul_pwPiece_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Ico).mpr
    ((intervalIntegrable_iff_integrableOn_Ico_of_le (certDataValid.1 k (Finset.mem_range.mp hk)).le).mp
      ((intervalIntegrable_log_sub x _ _).mul_continuousOn (continuous_pwAff eCert GCert k).continuousOn))

theorem exists_upPanel_cover (x : ℝ) (hxa : aCert ≤ x) (hxb : x ≤ bCert) :
    ∃ i < N_UP_PANELS,
      (((upPanelState i).1 : ℝ) / S) - (((upPanelState i).2.1 : ℝ) / S) ≤ x ∧
      x ≤ (((upPanelState i).1 : ℝ) / S) + (((upPanelState i).2.1 : ℝ) / S) := by
  have htop := checkUpPanelTile_extract N_UP_PANELS upPanel_tile_ok
  suffices ∀ (k : ℕ), k ≤ N_UP_PANELS →
      x ≤ (((upPanelState (k - 1)).1 : ℝ) / S) + (((upPanelState (k - 1)).2.1 : ℝ) / S) →
      0 < k →
      ∃ i < k,
        (((upPanelState i).1 : ℝ) / S) - (((upPanelState i).2.1 : ℝ) / S) ≤ x ∧
        x ≤ (((upPanelState i).1 : ℝ) / S) + (((upPanelState i).2.1 : ℝ) / S) by
    have hlast := (htop 255 (by unfold N_UP_PANELS; decide)).2
    simp only [↓reduceIte] at hlast
    have hhi : (((upPanelState 255).1 : ℝ) / S) + (((upPanelState 255).2.1 : ℝ) / S) = bCert := by
      rw [← add_div]
      have hR : (((upPanelState 255).1 + (upPanelState 255).2.1 : Int) : ℝ) = (getKnot N_SEGS : ℝ) := by
        exact_mod_cast hlast
      push_cast at hR; rw [hR, ← eCert_eq_getKnot N_SEGS]; rfl
    have hNm1 : N_UP_PANELS - 1 = 255 := rfl
    exact this N_UP_PANELS le_rfl (by rw [hNm1, hhi]; exact hxb) (by unfold N_UP_PANELS; decide)
  intro k; induction k with
  | zero => intro _ _ h0; omega
  | succ k ih =>
    intro hkN hxhi _
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, Nat.zero_lt_one, ?_, hxhi⟩
      have h0 : (((upPanelState 0).1 : ℝ) / S) - (((upPanelState 0).2.1 : ℝ) / S) = aCert := by
        rw [← sub_div]
        have hR : (((upPanelState 0).1 - (upPanelState 0).2.1 : Int) : ℝ) = (getKnot 0 : ℝ) := by
          exact_mod_cast upPanel_start_ok
        push_cast at hR; rw [hR, ← eCert_eq_getKnot 0]; rfl
      linarith
    · by_cases hge : (((upPanelState k).1 : ℝ) / S) - (((upPanelState k).2.1 : ℝ) / S) ≤ x
      · exact ⟨k, Nat.lt_succ_self k, hge, hxhi⟩
      · have htile := (htop (k - 1) (by omega)).2
        have hneLast : k - 1 ≠ 255 := by unfold N_UP_PANELS at hkN; omega
        rw [ite_eq_right hneLast, show k - 1 + 1 = k by omega] at htile
        have htileR : (((upPanelState (k - 1)).1 : ℝ) / S) + (((upPanelState (k - 1)).2.1 : ℝ) / S) =
            (((upPanelState k).1 : ℝ) / S) - (((upPanelState k).2.1 : ℝ) / S) := by
          rw [← add_div, ← sub_div]
          have hR : (((upPanelState (k - 1)).1 + (upPanelState (k - 1)).2.1 : Int) : ℝ) =
              (((upPanelState k).1 - (upPanelState k).2.1 : Int) : ℝ) := by exact_mod_cast htile
          push_cast at hR; rw [hR]
        obtain ⟨i, hik, h1, h2⟩ := ih (by omega) (by linarith) (by omega)
        exact ⟨i, Nat.lt_succ_of_lt hik, h1, h2⟩

theorem cert_u1_on_ab :
    ∀ x : ℝ, aCert ≤ x → x ≤ bCert → (∀ j : Fin N_POLYS, evalR (certQ j) x ≠ 0) →
      0 ≤ (∫ y, Real.log |x - y| ∂bdCert.meas) - ∑ j : Fin N_POLYS, certW j * Real.log |evalR (certQ j) x| := by
  intro x hxa hxb hQne
  obtain ⟨i, hiN, hxLo, hxHi⟩ := exists_upPanel_cover x hxa hxb
  have hDesc := upPanel_desc i hiN
  have hLen := (checkUpPanelTile_extract N_UP_PANELS upPanel_tile_ok i hiN).1
  have hroot_div : (Int.mul 4 SI) % ((2 ^ (upPanelPath i).length : Nat) : Int) = 0 := by
    have hpow_dvd : (2 ^ (upPanelPath i).length : Nat) ∣ 4 * S := by
      have h1 : (2 ^ (upPanelPath i).length : Nat) ∣ 2 ^ 30 := Nat.pow_dvd_pow 2 hLen
      have h2 : 2 ^ 30 ∣ 4 * S := by decide +kernel
      exact dvd_trans h1 h2
    have hSI : SI = (S : Int) := rfl
    change (4 * SI) % _ = 0
    rw [hSI]
    exact Int.dvd_iff_emod_eq_zero.mp (by exact_mod_cast hpow_dvd)
  have hroot_hh : (0 : Int) < Int.mul 4 SI := by decide +kernel
  have hws : ∀ k < certPolys.length,
      0 ≤ certW2List.getD k 0 ∧ InIv (certW2List.getD k 0) (certPolys.getD k ([], ivZero)).2 := by
    intro k hk
    have hkP : k < N_POLYS := hk
    rw [certW2List_getD ⟨k, hkP⟩]
    exact ⟨by linarith [certW_nonneg ⟨k, hkP⟩], certW2_inIv ⟨k, hkP⟩⟩
  have hne_list : ∀ k < certPolys.length, evalHighToLow (certPolys.getD k ([], ivZero)).1 x ≠ 0 := by
    intro k hk
    rw [certPolys_eval_eq ⟨k, hk⟩ x]
    exact hQne ⟨k, hk⟩
  obtain ⟨fL, remWs, hhP, hmLo, hmHi, hRLen, hRWs, hRMem, hLenL, hL, hPotEq⟩ :=
    followUpperPanelPath_sound certDataValid certTreeValid (upPanelPath i) rootUpperState (fun _ => 0) certW2List
      hroot_hh hroot_div (by dsimp [rootUpperState]; omega) (by dsimp [rootUpperState]; omega)
      (by dsimp [rootUpperState]; rw [certPolys_length, certW2List_length]) hws certPolys_hlogAll
      (Or.inr rfl) (localZero15_valid _ _)
  rw [hDesc] at hhP hmLo hmHi hRLen hRWs hRMem hLenL hL hPotEq
  have hidxMap : ∀ k < (upPanelState i).2.2.2.2.length,
      ∃ j < certPolys.length, certPolys.getD j ([], ivZero) = (upPanelState i).2.2.2.2.getD k ([], ivZero) := fun k hk => by
    have hmem : (upPanelState i).2.2.2.2[k]'hk ∈ certPolys := hRMem _ (List.getElem_mem hk)
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨j, hj, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk, Option.getD_some, hjeq]
  have hlogRem : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
      ∀ k < (upPanelState i).2.2.2.2.length,
        (polyShift ((upPanelState i).2.2.2.2.getD k ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 := by
    intro m h hm hh1 hh4 k hk; obtain ⟨j, hj, hjeq⟩ := hidxMap k hk; rw [← hjeq]; exact certPolys_hlogAll m h hm hh1 hh4 j hj
  have hne_rem : ∀ k < (upPanelState i).2.2.2.2.length, evalHighToLow ((upPanelState i).2.2.2.2.getD k ([], ivZero)).1 x ≠ 0 := by
    intro k hk; obtain ⟨j, hj, hjeq⟩ := hidxMap k hk; rw [← hjeq]; exact hne_list j hj
  have hpos := verifyUpperPanelTreeFast_sound certDataValid certTreeValid
    (getKS := getKS) (fun _ _ => ⟨rfl, rfl⟩)
    hRLen hRWs hlogRem
    28 (upPanelState i).1 (upPanelState i).2.1 fL (upPanelState i).2.2.1
    (upPanelState i).2.2.2.1 (upPanelCmds i) hhP hmLo hmHi hLenL hL
    (by have := upPanel_ok i hiN; rw [this])
    x hxLo hxHi hne_rem
  have hpot := hPotEq x
  dsimp [rootUpperState] at hpot
  rw [root_nodesNegTwoPot_upper] at hpot
  have hsum_eq : ∑ k ∈ Finset.range certPolys.length,
      certW2List.getD k 0 * Real.log |evalHighToLow (certPolys.getD k ([], ivZero)).1 x| =
      2 * ∑ j : Fin N_POLYS, certW j * Real.log |evalR (certQ j) x| := by
    rw [certPolys_length, ← Fin.sum_univ_eq_sum_range (fun k =>
      certW2List.getD k 0 * Real.log |evalHighToLow (certPolys.getD k ([], ivZero)).1 x|),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [certW2List_getD j, certPolys_eval_eq j x]; ring
  have hint_eq : ∫ y, Real.log |x - y| ∂bdCert.meas = ∫ y, Real.log |x - y| * Trace86.pwLin N_SEGS eCert GCert y :=
    bdCert_integral_eq (fun y => Real.log |x - y|)
  rw [hint_eq]
  linarith

end Trace86.Cert
