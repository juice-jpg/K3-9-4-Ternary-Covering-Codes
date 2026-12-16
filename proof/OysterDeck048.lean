import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck048OKc6912 : Span terminate 6912 6936:=spanProof terminate 6912 24 (by decide +kernel)
theorem OysterDeck048OKc6936 : Span terminate 6936 6960:=spanProof terminate 6936 24 (by decide +kernel)
theorem OysterDeck048OKc6960 : Span terminate 6960 6984:=spanProof terminate 6960 24 (by decide +kernel)
theorem OysterDeck048OKc6984 : Span terminate 6984 7008:=spanProof terminate 6984 24 (by decide +kernel)
theorem OysterDeck048OKc7008 : Span terminate 7008 7032:=spanProof terminate 7008 24 (by decide +kernel)
theorem OysterDeck048OKc7032 : Span terminate 7032 7056:=spanProof terminate 7032 24 (by decide +kernel)
theorem OysterDeck048OK : Span terminate 6912 7056:=(spanJoin (spanJoin OysterDeck048OKc6912 (spanJoin OysterDeck048OKc6936 OysterDeck048OKc6960)) (spanJoin OysterDeck048OKc6984 (spanJoin OysterDeck048OKc7008 OysterDeck048OKc7032)))
end K3.Oyster
